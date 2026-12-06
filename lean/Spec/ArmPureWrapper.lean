import Spec.ApplePureFrameWitness

/-! Restricted word interpreter for the SHAKE pure API on the measured Apple image.
Each public entry forwards to the shared `shake::slh` dispatcher. The dispatcher rejects
long contexts (and, for verification, signatures of the wrong length). An empty message
takes the framed path: a moved copy of the shared frame builder, whose byte construction
has its own certificate, then the internal operation. A nonempty message is passed whole to
the out-of-line context routine (`shake_sign_ctx` or `shake_verify_ctx`), whose result is
taken by its contract: the internal operation on `withContext msg ctx`. Its body is not
replayed here. Callee results are abstract ABI data; only transfers can carry them to
the public result. -/
namespace Spec.ArmPureWrapper
open ArmKeygen

inductive Mode | verify | sign | deterministic deriving BEq, DecidableEq, Repr
structure Image where
  mode : Mode
  n : Nat
  param : Nat
  /-- The 36-byte parameter record at `param`, from which the dispatcher computes the
  signature length. -/
  params : List Nat
  sigBytes : Nat
  entry : Nat
  words : Array Nat
  dispatch : Nat
  dispatchWords : Array Nat
  frame : Nat
  frameWords : Array Nat
  core : Nat
  fast : Nat
  free : Nat
deriving Repr

inductive Result | rejected | framed | fast deriving BEq, DecidableEq, Repr

def route (m : Mode) (ctxOK sigOK empty : Bool) : Result :=
  if !ctxOK || (m == .verify && !sigOK) then .rejected else if empty then .framed else .fast

private def capacity := unknown 110 2
private def framed := unknown 111 2
private def frameLen := unknown 112 2
private def verdict := unknown 113 2
private def descriptor := unknown 114 6
private def fastVerdict := unknown 115 2
private def fastDescriptor := unknown 116 6
private def resultAddr := 0x900000
private def fresh (r : Nat) := unknown r 2
/-- Incoming context slice registers. -/
private def ctxReg (a : Image) := if a.mode == .verify then 4 else 2

def code (a : Image) (pc : Nat) : Option Nat := do
  guard (pc%4 == 0)
  if region pc 4 a.entry (4*a.words.size) then a.words[(pc-a.entry)/4]?
  else if region pc 4 a.dispatch (4*a.dispatchWords.size) then a.dispatchWords[(pc-a.dispatch)/4]?
  else none

structure Run where
  s : State
  phase : Nat := 0
  ctxTest : Bool := false
  sigEq : Option Bool := none
  msgTest : Bool := false

def initial (a : Image) : State :=
  let words := (List.range 9).map fun j =>
    ((a.params.drop (4*j)).take 4).zipIdx.foldl (fun sum (b,k) => sum+b*256^k) 0
  let s : State := {pc := a.entry, m := write {} a.param words}
  if a.mode == .verify then s
  else {put (put s 8 (num resultAddr)) 4 (num sk) with m := write s.m sk (secret a.n)}

def tick (a : Image) (ctxOK sigOK empty : Bool) (r : Run) : Option Run := do
  let s := r.s
  let pc := s.pc
  let c : Config := ⟨a.n,0,0,a.entry,0,a.param,a.params,true,.shake⟩
  let gated := r.ctxTest && ctxOK && (a.mode != .verify || r.sigEq == some true) && r.msgTest
  let ret := fun (t : State) => do
    return {t with pc := ← if g s 30 == unknown 30 2 then some stop else natVal (g s 30)}
  let (cr,cl) := (fresh (ctxReg a), fresh (ctxReg a+1))
  if pc == a.frame then
    guard (gated && empty && r.phase == 0 && g s 0 == fresh 0 && g s 1 == num 0 && g s 2 == cr && g s 3 == cl)
    let out ← natVal (g s 8)
    guard (region out 24 s.sp (stack-s.sp) && out%4 == 0)
    return {r with s := ← ret {clobber s 150 with m := write s.m out (capacity ++ framed ++ frameLen)}, phase := 1}
  if pc == a.core then
    guard (r.phase == 1 && g s 0 == num a.param && g s 1 == framed && g s 2 == frameLen)
    if a.mode == .verify then
      guard (g s 3 == fresh 2 && g s 4 == fresh 3 && g s 5 == fresh 6 && g s 6 == num (2*a.n))
      return {r with s := ← ret (put (clobber s 200) 0 verdict), phase := 2}
    guard (g s 3 == num sk && g s 4 == num (4*a.n))
    if a.mode == .deterministic then
      let p ← natVal (g s 5)
      guard (region p a.n s.sp (stack-s.sp) && (← read s.m p a.n) == ArmKeygen.block a.n 2)
    else guard (g s 5 == fresh 5)
    let out ← natVal (g s 8)
    guard (region out 24 s.sp (stack-s.sp) && out%4 == 0)
    return {r with s := ← ret {clobber s 200 with m := write s.m out descriptor}, phase := 2}
  if pc == a.free then
    guard (r.phase == 2 && g s 0 == framed && g s 1 == capacity && g s 2 == num 1)
    return {r with s := ← ret (clobber s 250), phase := 3}
  if pc == a.fast then
    guard (gated && !empty && r.phase == 0 && g s 0 == num a.param && g s 1 == fresh 0 && g s 2 == fresh 1)
    if a.mode == .verify then
      guard (g s 3 == cr && g s 4 == cl && g s 5 == fresh 2 && g s 6 == fresh 3 && g s 7 == fresh 6 &&
        (← read s.m s.sp 8) == num (2*a.n))
      return {r with s := ← ret (put (clobber s 300) 0 fastVerdict), phase := 4}
    guard (g s 3 == cr && g s 4 == cl && g s 5 == num sk && g s 6 == num (4*a.n) && g s 8 == num resultAddr)
    if a.mode == .deterministic then
      let p ← natVal (g s 7)
      guard (region p a.n s.sp (stack-s.sp) && (← read s.m p a.n) == ArmKeygen.block a.n 2)
    else guard (g s 7 == fresh 5)
    return {r with s := ← ret {clobber s 300 with m := write s.m resultAddr fastDescriptor}, phase := 4}
  let w ← code a pc
  let next := {s with pc := pc+4}
  let target := addr pc (4*signExt ((w/32)%2^19) 19)
  if w &&& 0xffc0001f == 0xf100001f && w/1024%4096 == 255 then
    guard (!r.ctxTest && g s (w/32%32) == cl)
    return {r with s := {next with ls := some ctxOK}, ctxTest := true}
  if w &&& 0xffe0fc1f == 0xeb00001f then
    -- The signature length against the length the dispatcher computes from the record.
    guard (a.mode == .verify && r.ctxTest && ctxOK && r.sigEq.isNone && g s (w/32%32) == fresh 3 &&
      natVal (g s (w/65536%32)) == some a.sigBytes)
    return {r with s := next, sigEq := some sigOK}
  if w &&& 0xff00001f == 0x54000008 then
    return {r with s := {next with pc := if (← s.ls) then next.pc else target}}
  if w &&& 0xff00001f == 0x54000001 then
    return {r with s := {next with pc := if (← r.sigEq) then next.pc else target}}
  if w &&& 0xff000000 == 0xb4000000 then
    let v := g s (w%32)
    if v == fresh 1 then
      guard (r.ctxTest && ctxOK && (a.mode != .verify || r.sigEq == some true) && !r.msgTest)
      return {r with s := {next with pc := if empty then target else next.pc}, msgTest := true}
    -- A Vec holding the two framing bytes has positive capacity.
    guard (r.phase == 2 && v == capacity)
    return {r with s := next}
  if w &&& 0x7fe08000 == 0x1b000000 then
    let x := (← natVal (g s (w/32%32)))*(← natVal (g s (w/65536%32)))+(← natVal (g s (w/1024%32)))
    return {r with s := put next (w%32) (num (x%(if w/2^31 == 0 then radix else 2^64)))}
  if w &&& 0xffe00000 == 0x8b000000 then
    let x := (← natVal (g s (w/32%32)))+(← natVal (g s (w/65536%32)))*2^(w/1024%64)
    return {r with s := put next (w%32) (num (x%2^64))}
  if w &&& 0xffffffe0 == 0x92800000 then
    return {r with s := put next (w%32) (num (2^64-1))}
  return {r with s := ← step c s w (some ([(sk,4*a.n),(a.param,36)], if a.mode == .verify then [] else [(resultAddr,24)]))}

def run (a : Image) (ctxOK sigOK empty : Bool) : Option Result := do
  guard (a.params.length == 36 && ArmPureFrame.copyOf LinkedApplePureFrame.image a.frame a.frameWords)
  let start := initial a
  let mut r : Run := {s := start}
  for _ in [:160] do
    if r.s.pc == stop then break
    r ← tick a ctxOK sigOK empty r
  let s := r.s
  -- X30 is not callee-saved. The final RET reached `stop` through the caller's link value.
  guard (s.pc == stop && s.sp == stack && r.ctxTest && (List.range 12).all (fun i => g s (18+i) == g start (18+i)))
  let res := route a.mode ctxOK sigOK empty
  match res with
  | .rejected =>
    guard (r.phase == 0 && !r.msgTest)
    if a.mode == .verify then guard (g s 0 == num 0)
    else guard ((← read s.m resultAddr 8) == num (2^64-1))
  | .framed =>
    guard (r.phase == 3)
    if a.mode == .verify then guard (g s 0 == verdict)
    else guard ((← read s.m resultAddr 24) == descriptor)
  | .fast =>
    guard (r.phase == 4)
    if a.mode == .verify then guard (g s 0 == fastVerdict)
    else guard ((← read s.m resultAddr 24) == fastDescriptor)
  return res

/-- Successful shared-framer observation used by both public consumers. Slice/Vec
sizes fit the signed allocation limit, and the context guard selected this path. -/
structure Frame (msg ctx : Bytes) where
  choices : ArmPureFrame.Choices
  parts : List ArmPureFrame.Piece
  short : ctx.length ≤ 255
  fits : 2 + ctx.length + msg.length < 2^63
  result : ArmPureFrame.run LinkedApplePureFrame.image choices = some parts
  contextEmpty : choices.emptyC = decide (ctx = [])
  messageEmpty : choices.emptyM = decide (msg = [])

/-- The frame observation exists for every bounded input and every successful
allocator branch history, including empty context and empty message. -/
def Frame.ofAllocation (msg ctx : Bytes) (short : ctx.length ≤ 255)
    (fits : 2 + ctx.length + msg.length < 2^63) (firstOne reserveC reserveM : Bool) : Frame msg ctx :=
  let b : ArmPureFrame.Choices :=
    ⟨firstOne,reserveC,reserveM,decide (ctx = []),decide (msg = [])⟩
  ⟨b,ArmPureFrame.expected b,short,fits,LinkedApplePureFrame.checked b,rfl,rfl⟩

def Frame.payload {msg ctx} (f : Frame msg ctx) := f.parts.flatMap (ArmPureFrame.bytes msg ctx)

theorem Frame.payload_eq {msg ctx} (f : Frame msg ctx) : f.payload = withContext msg ctx :=
  LinkedApplePureFrame.framed f.result msg ctx f.contextEmpty f.messageEmpty

/-- Specialize the opaque unsigned comparisons to the supplied slices. -/
def execute (a : Image) (msg ctx sig : Bytes) :=
  run a (decide (ctx.length ≤ 255)) (decide (sig.length = a.sigBytes)) (decide (msg = []))

def verifyReturn (r : Result) (core fast : Bool) := match r with
  | .rejected => false | .framed => core | .fast => fast
def signReturn (r : Result) (core fast : Bytes) := match r with
  | .rejected => none | .framed => some core | .fast => some fast

/-- An admitted call takes the framed route exactly for the empty message. -/
theorem accepted {a msg ctx sig} (paths : ∀ c s e, run a c s e = some (route a.mode c s e))
    (short : ctx.length ≤ 255) (size : a.mode = .verify → sig.length = a.sigBytes) :
    execute a msg ctx sig = some (if msg = [] then .framed else .fast) := by
  rw [execute, paths]
  cases hm : a.mode
  · by_cases e : msg = [] <;>
      simp [route, short, e, show (Mode.verify == .verify) = true from rfl, size hm]
  all_goals by_cases e : msg = [] <;> simp [route, short, e,
    show (Mode.sign == .verify) = false from rfl, show (Mode.deterministic == .verify) = false from rfl]

theorem signReturn_accepted (c : Prop) [Decidable c] (x y : Bytes) :
    signReturn (if c then .framed else .fast) x y = some (if c then x else y) := by
  by_cases h : c <;> simp [h, signReturn]

theorem verifyReturn_accepted (c : Prop) [Decidable c] (x y : Bool) :
    verifyReturn (if c then .framed else .fast) x y = if c then x else y := by
  by_cases h : c <;> simp [h, verifyReturn]

theorem verify_eq {a p msg sig ctx pk r core fast}
    (paths : ∀ c s e, run a c s e = some (route a.mode c s e)) (mode : a.mode = .verify)
    (size : a.sigBytes = p.sigBytes) (actual : execute a msg ctx sig = some r)
    (framedCore : ctx.length ≤ 255 → msg = [] → core = slhVerifyInternal p (withContext msg ctx) sig pk)
    (fastCore : ctx.length ≤ 255 → msg ≠ [] → fast = slhVerifyInternal p (withContext msg ctx) sig pk) :
    verifyReturn r core fast = slhVerify p msg sig ctx pk := by
  rw [execute, paths, mode, Option.some.injEq] at actual
  subst actual
  have long : ctx.length > 255 ↔ ¬ctx.length ≤ 255 := by omega
  by_cases h : ctx.length ≤ 255
  · by_cases l : sig.length = p.sigBytes
    · by_cases e : msg = []
      · rw [framedCore h e]; simp [route, verifyReturn, slhVerify, h, l, size, e, long]
      · rw [fastCore h e]; simp [route, verifyReturn, slhVerify, h, l, size, e, long]
    · simp [route, verifyReturn, slhVerify, slhVerifyInternal, h, l, size, long, show (Mode.verify == .verify) = true from rfl]
  · simp [route, verifyReturn, slhVerify, h, long]

theorem sign_eq {a p msg ctx sk rand r sig core fast}
    (paths : ∀ c s e, run a c s e = some (route a.mode c s e)) (mode : a.mode ≠ .verify)
    (actual : execute a msg ctx sig = some r)
    (framedCore : ctx.length ≤ 255 → msg = [] → core = slhSignInternal p (withContext msg ctx) sk rand)
    (fastCore : ctx.length ≤ 255 → msg ≠ [] → fast = slhSignInternal p (withContext msg ctx) sk rand) :
    signReturn r core fast = slhSign p msg ctx sk rand := by
  have m : (a.mode == .verify) = false := by revert mode; cases a.mode <;> decide
  rw [execute, paths, Option.some.injEq] at actual
  subst actual
  have long : ctx.length > 255 ↔ ¬ctx.length ≤ 255 := by omega
  by_cases h : ctx.length ≤ 255
  · by_cases e : msg = []
    · rw [framedCore h e]; simp [route, signReturn, slhSign, h, m, e, long]
    · rw [fastCore h e]; simp [route, signReturn, slhSign, h, m, e, long]
  · simp [route, signReturn, slhSign, h, long]
end Spec.ArmPureWrapper
