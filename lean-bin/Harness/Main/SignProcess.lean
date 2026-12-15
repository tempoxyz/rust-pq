/-
Shared signing process for SHA-2 and SHAKE. The family-specific part supplies
the loaded tables and the proof of the public wrapper's call through the
internal signer. Parsing, dispatch, write_all and exit are proved here once.
-/
import Harness.Main.SignApi

open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup
  KeccakBin.Round Harness.Alloc Harness.Shake

namespace Harness.Main.Sign.ProcessProof

arm64_proof_prelude

abbrev keyMem (f : Form) (tables : SepProp) (sk rnd : List (BitVec 8)) : SepProp :=
  (0x1244642#64 ↦ₛ sk) ∗ (rndAddr f ↦ₛ rnd) ∗ tables

abbrev result (p : _root_.Spec.Params) (msg ctx sk rnd : List (BitVec 8)) :=
  _root_.Spec.slhSignInternal p (wcBytes msg ctx) sk rnd

abbrev finalPost (s : State) (sig : List (BitVec 8)) (sf : State) (_ : SepProp) : Prop :=
  sf.status = .Running ∧ sf.pc = 0x213318#64 ∧
  sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
  sf.trace = s.trace ++ TraceEvent.ofBytes .stdout sig

def Run (g : Family) (f : Form) (p : _root_.Spec.Params) (depth : Nat) (tables : SepProp) : Prop :=
  ∀ (s : State) (msg ctx sk rnd : List (BitVec 8))
    (_hsk : sk.length = 4 * nbytes f) (_hrnd : rnd.length = nbytes f)
    (_hctx : ctx.length < 256) (_hm : msg.length < 0x100000)
    (F : SepProp)
    (_hpc : s.pc = apiEntry g f) (_hrun : s.status = .Running) (_hal : s.sp.toNat % 16 = 0)
    (_hx0 : s.readReg64 (.gpr 0#5) = s.sp)
    (_hx1 : s.readReg64 (.gpr 1#5) = ctxAddr f + BitVec.ofNat 64 ctx.length)
    (_hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (_hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ctx.length)
    (_hx30 : s.readReg64 (.gpr 30#5) = afterSign g f),
    SepWP Harness.Text.mainProg 0x213318#64 s
      (stackFrameAt s.sp depth ∗ ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
       (ctxAddr f ↦ₛ ctx) ∗ HeapAt 0 ∗ (keyMem f tables sk rnd ∗ memRegion s.sp 24 ∗ F))
      (finalPost s (result p msg ctx sk rnd))

abbrev request (g : Family) (f : Form) (sk rnd ctx msg : List (BitVec 8)) : List (BitVec 8) :=
  [1#8, setId g f] ++ sk ++ rnd ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ msg

theorem splitInput (g : Family) (f : Form) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 4 * nbytes f) (hrnd : rnd.length = nbytes f) :
    (0x1244640#64 ↦ₛ request g f sk rnd ctx msg) =
      (0x1244640#64 ↦₈ 1#8) ∗ (0x1244641#64 ↦₈ setId g f) ∗
      (0x1244642#64 ↦ₛ sk) ∗ (rndAddr f ↦ₛ rnd) ∗
      (clAddr f ↦₈ BitVec.ofNat 8 ctx.length) ∗ (ctxAddr f ↦ₛ ctx) ∗
      ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) := by
  cases f <;> simp only [request, List.append_assoc, List.cons_append, List.nil_append, pointsToBytes_cons,
    pointsToBytes_append, hsk, hrnd, nbytes, ctxAddr, clAddr, rndAddr, Nat.reduceMul, BitVec.reduceAdd]

theorem stackSplit (depth : Nat) (hd : depth ≤ 262000) (S : BitVec 64) :
    memRegion (S - BitVec.ofNat 64 (depth + 208)) (depth + 208) =
      stackFrameAt (S - 0xd0#64) depth ∗ memRegion (S - 0xd0#64) 24 ∗
      memRegion (S - 0xb8#64) 168 ∗ memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion (S - 0xd0#64) depth (by omega),
    show S - 0xd0#64 - BitVec.ofNat 64 depth = S - BitVec.ofNat 64 (depth + 208) by bv_omega]
  rw [memRegion_split' (b := S - BitVec.ofNat 64 (depth + 208)) (N := (depth + 208)) (n := depth) (k := 208)
      (b' := S - 0xd0#64) rfl (by bv_omega) (by omega),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 24) (k := 184)
      (b' := S - 0xb8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xb8#64) (N := 184) (n := 168) (k := 16)
      (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8)
      (b' := S - 8#64) rfl (by bv_omega) (by decide)]

abbrev initial (g : Family) (f : Form) (depth : Nat) (tables : SepProp) (S : BitVec 64) : SepProp :=
  (table g f ↦₃₂ᵣ jump g f) ∗ tables ∗
    memRegion (S - BitVec.ofNat 64 (depth + 208)) (depth + 208) ∗
    HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)

set_option maxHeartbeats 16000000 in
theorem fromEntry (g : Family) (f : Form) (p : _root_.Spec.Params)
    (depth : Nat) (tables : SepProp) (hd : depth ≤ 262000)
    (run : Run g f p depth tables) (s : State) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 4 * nbytes f) (hrnd : rnd.length = nbytes f) (hctx : ctx.length < 256)
    (hlen : prefixLen f + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = request g f sk rnd ctx msg) :
    SepWP Harness.Text.mainProg 0x213318#64 s (initial g f depth tables s.sp)
      (finalPost s (result p msg ctx sk rnd)) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  unfold initial
  rw [stackSplit depth hd s.sp]
  generalize hK : (tables ∗ HeapAt 0 ∗
    stackFrameAt (s.sp - 0xd0#64) depth ∗ memRegion (s.sp - 0xd0#64) 24 ∗
    memRegion (s.sp - 0xb8#64) 168 ∗ memRegion (s.sp - 8#64) 8) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
    ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (table g f ↦₃₂ᵣ jump g f) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (table g f ↦₃₂ᵣ jump g f) ∗ K)) (by ac_rfl) ?_
  have hinlen : (request g f sk rnd ctx msg).length = prefixLen f + ctx.length + msg.length := by
    simp [request, hsk, hrnd]
    cases f <;> simp [nbytes, prefixLen] <;> omega
  have hpos : 0 < prefixLen f := by cases f <;> decide
  refine read_with_base_wp s1 (request g f sk rnd ctx msg) _ (by omega) (by omega)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' h10' htr2
  rw [splitInput g f sk rnd ctx msg hsk hrnd]
  generalize hD : ((0x1244640#64 + BitVec.ofNat 64 (request g f sk rnd ctx msg).length) ↦ₛ
    List.drop (request g f sk rnd ctx msg).length (List.replicate 0x100000 0#8)) = D
  refine sepWP_of_pre_eq (P' := Header g f (BitVec.ofNat 8 ctx.length) ∗
    ((0x1244642#64 ↦ₛ sk) ∗ (rndAddr f ↦ₛ rnd) ∗ (ctxAddr f ↦ₛ ctx) ∗
      ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗ D ∗
      ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K)) (by unfold Header; ac_rfl) ?_
  have hcl : (BitVec.ofNat 8 ctx.length).toNat = ctx.length := by rw [BitVec.toNat_ofNat]; omega
  have hLn : (BitVec.ofNat 64 (request g f sk rnd ctx msg).length).toNat =
      prefixLen f + ctx.length + msg.length := by rw [BitVec.toNat_ofNat, hinlen]; omega
  refine dispatch g f s2 (BitVec.ofNat 8 ctx.length) _ _ _ _ hpc2 hrun2 h9' h10'
    (by rw [hcl, hLn]; omega) (by rw [hLn]; omega) ?_
  intro s3 pc3 run3 sp3 r0 r1 r2 r3 r30 tr3
  rw [ze_ofNat8 _ hctx] at r1 r2 r3
  have r2' : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length := by
    rw [r2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_sub, hLn]
    cases f <;> simp only [prefixLen, BitVec.toNat_ofNat] at hlen ⊢ <;> omega
  have hS3 : s3.sp = s.sp - 0xd0#64 := by rw [sp3, hsp2, hsp1]
  have hal3 : s3.sp.toNat % 16 = 0 := by rw [hS3]; bv_omega
  have hpost : finalPost s (result p msg ctx sk rnd) = finalPost s3 (result p msg ctx sk rnd) := by
    funext sf P; unfold finalPost; rw [tr3, htr2, htr1]
  rw [hpost]
  refine sepWP_of_pre_eq ?_ (run s3 msg ctx sk rnd hsk hrnd hctx (by omega)
    (Header g f (BitVec.ofNat 8 ctx.length) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗
      memRegion (s.sp - 0xb8#64) 168 ∗ memRegion (s.sp - 8#64) 8)
    pc3 run3 hal3 (by rw [r0, sp3]) r1 r2' r3 r30)
  rw [← hK, hS3]
  unfold keyMem
  ac_rfl

/-- Canonical harness request, with arbitrary 4n-byte private key, n-byte
additional randomness, context and message fitting the input buffer. -/
abbrev Pre (g : Family) (f : Form) (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ sk rnd ctx msg : List (BitVec 8), sk.length = 4 * nbytes f ∧ rnd.length = nbytes f ∧
    ctx.length < 256 ∧ prefixLen f + ctx.length + msg.length < 0x100000 ∧
    inputs.stdin = request g f sk rnd ctx msg

/-- The complete byte stream is the value returned by FIPS 205 Algorithm 22. -/
abbrev Post (g : Family) (f : Form) (p : _root_.Spec.Params) (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ sk rnd ctx msg : List (BitVec 8), sk.length = 4 * nbytes f → rnd.length = nbytes f → ctx.length < 256 →
    inputs.stdin = request g f sk rnd ctx msg →
    _root_.Spec.slhSign p msg ctx sk rnd = some out.stdout

theorem request_inj {g : Family} {f : Form} {sk rnd ctx msg sk' rnd' ctx' msg' : List (BitVec 8)}
    (hsk : sk.length = sk'.length) (hrnd : rnd.length = rnd'.length) (hc : ctx.length < 256)
    (hc' : ctx'.length < 256)
    (h : request g f sk rnd ctx msg = request g f sk' rnd' ctx' msg') :
    sk = sk' ∧ rnd = rnd' ∧ ctx = ctx' ∧ msg = msg' := by
  simp only [request, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at h
  obtain ⟨h1, h⟩ := List.append_inj h hsk
  obtain ⟨h2, h⟩ := List.append_inj h hrnd
  simp only [List.cons.injEq] at h
  obtain ⟨hb, h⟩ := h
  have hl : ctx.length = ctx'.length := by
    have := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_ofNat] at this
    omega
  obtain ⟨h3, h4⟩ := List.append_inj h hl
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 4000000 in
theorem correct (g : Family) (f : Form) (p : _root_.Spec.Params)
    (depth : Nat) (tables : SepProp) (hd : depth ≤ 262000)
    (init : ∀ {inputs : ProcessInputs} {s0 : State}, harnessElf.loadState inputs = .ok s0 →
      InitialStackInfo harnessElf inputs s0 → s0.mem ⊨ initial g f depth tables s0.sp)
    (run : Run g f p depth tables) : ElfCorrect Harness.elfBytes (Pre g f) (Post g f p) := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, sk, rnd, ctx, msg, hsk, hrnd, hctx, hlen, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init hload hinfo
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hwp := fromEntry g f p depth tables hd run s0 sk rnd ctx msg hsk hrnd hctx hlen (by rw [hinfo.s0_pc]; rfl)
    hinfo.s0_status hal (by rw [hinfo.s0_fs]; exact stdinFd_init inputs)
    (by rw [hinfo.s0_fs]; exact hstdin)
  refine ElfImageCorrect.of_noHooks_exits_with (Program.NoHooks.of_eq_none rfl rfl) hload
    (codeLoaded hload) ?_
  refine exits_with_of_reaches_pc (SepWP.to_reaches_pc hwp (R := emp) (by rw [sepConj_emp]; exact hm))
    (fun sm hpcm hrunm hmid => ?_)
  obtain ⟨_, _, _, _, hx0, hx8, htr⟩ := hmid
  refine exits_with_step hrunm
    (by rw [hpcm]; exact Program.fetch_of_hasCode_decodeAt 4 swrite_hasCode (by rfl) (by rfl)) ?_
  rw [show BitVec.extractLsb' 5 16 3556769793#32 = 0#16 from by decide, Program.evalInst_svc0,
    show Harness.Text.mainProg.svc = Syscall.standard from rfl,
    evalSvc_standard, ← show execSyscall = Syscall.standard from rfl,
    execSyscall_exit_group sm (by simpa using hx8)]
  refine exits_with_refl (by simp [hx0]) ?_
  intro sk' rnd' ctx' msg' hsk' hrnd' hctx' hstdin'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := request_inj (by rw [hsk, hsk']) (by rw [hrnd, hrnd']) hctx hctx'
    (hstdin ▸ hstdin')
  simp only [ProcessOutcome.ofState]
  rw [show (sm.setStatus (.Exited (sm.readReg64 .x0))).trace = sm.trace from rfl, htr,
    hinfo.s0_trace, stdout_ofBytes1]
  simp only [_root_.Spec.slhSign, show ¬ctx.length > 255 by omega, ite_false,
    ProcessOutcome.traceStreamBytes, List.filterMap_nil, List.nil_append, result, Vfy16.wcBytes_eq_spec]

end Harness.Main.Sign.ProcessProof
