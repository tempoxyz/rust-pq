import HarnessX86.YCall
import HarnessX86.Keygen
import HarnessX86.EInline
import HarnessX86.EProof
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}

structure Variant where
  node : Tree.Code
  n : Nat
  frame : Nat
  gap : Nat
  root : Nat
  seed : Nat
  entry : Nat
  nodeRet : Nat
  storesEnd : Nat
  wrapRet : Nat
  written : Nat

structure Row where
  k : Variant
  p : Spec.Params
  id : Nat
  apiRet : Nat

abbrev g16 : Variant := ⟨Tree.n16,16,464,496,144,32,0x218b30,0x218df5,0x218e3c,0x22413d,0x204f07⟩
abbrev g24 : Variant := ⟨Tree.n24,24,208,240,8,32,0x218e60,0x218eaf,0x218f27,0x2241b9,0x204ffb⟩
abbrev g32 : Variant := ⟨Tree.n32,32,224,272,8,40,0x218f50,0x218f9f,0x21901c,0x224229,0x204f81⟩

abbrev r0 : Row := ⟨g16,Spec.sha2_128s,0,0x204b47⟩
abbrev r1 : Row := ⟨g16,Spec.sha2_128f,1,0x204e30⟩
abbrev r2 : Row := ⟨g24,Spec.sha2_192s,2,0x204cdb⟩
abbrev r3 : Row := ⟨g24,Spec.sha2_192f,3,0x204d40⟩
abbrev r4 : Row := ⟨g32,Spec.sha2_256s,4,0x204c11⟩
abbrev r5 : Row := ⟨g32,Spec.sha2_256f,5,0x204e95⟩

structure Shape (k : Variant) : Prop where
  size : 16≤k.n ∧ k.n≤32
  live : k.nodeRet<2^47 ∧ k.wrapRet<2^47 ∧ k.written<2^47
  gap : k.frame+k.n+8≤k.gap ∧ k.gap≤496 ∧ k.gap%16=0
  slots : 4≤k.root ∧ k.root+k.n≤k.frame-56 ∧ 4≤k.seed ∧ k.seed+(96+k.n)≤k.frame-56
  tree : Tree.known k.node
  eq : k.node.size=k.n
  narrow : k.n=16 → 32≤k.root

structure Valid (r : Row) : Prop where
  good : Keys.Params r.p r.k.node.w.q
  hn : r.p.n=r.k.n
  id : r.id<12
  pc : r.apiRet<2^47
  layers : 1≤r.p.d ∧ r.p.d≤22
  hp : r.p.hp≤9
  fit : X.fits 0 r.p.hp

macro "sha2_gen_shape" : tactic => `(tactic| (
  constructor <;> first | decide +kernel | (unfold Tree.known;first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))))

macro "sha2_gen_row" : tactic => `(tactic| (
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,by decide,by decide,by decide,by decide,?_⟩
  unfold X.fits;decide))

theorem shape16 : Shape g16 := by sha2_gen_shape
theorem shape24 : Shape g24 := by sha2_gen_shape
theorem shape32 : Shape g32 := by sha2_gen_shape
theorem valid0 : Valid r0 := by sha2_gen_row
theorem valid1 : Valid r1 := by sha2_gen_row
theorem valid2 : Valid r2 := by sha2_gen_row
theorem valid3 : Valid r3 := by sha2_gen_row
theorem valid4 : Valid r4 := by sha2_gen_row
theorem valid5 : Valid r5 := by sha2_gen_row

def args (k : Variant) (sp : Nat) (p : Spec.Params) : X.Args :=
  ⟨sp,sp+k.root,sp+k.frame,sp+k.seed,p.d-1,0⟩

structure Space (k : Variant) (sp : Nat) (m : Memory) : Prop where
  lo : bssEnd+12160≤sp
  hi : sp+k.gap+192≤2^47
  al : sp%16=0
  stack : m.accessible (sp-12160) (12160+k.gap+192) true
  input : m.accessible src 96 false
  const : Constants m

structure Data (k : Variant) (m : Memory) (sk prf pk : Bytes) : Prop where
  first : outBytes m src k.n=sk
  second : outBytes m (src+k.n) k.n=prf
  third : outBytes m (src+2*k.n) k.n=pk

variable {k : Variant} {r : Row} {b : Boot} {op set : BitVec 8}

theorem Space.wr (e : Space k sp m) {a n : Nat}
    (lo : sp-12160≤a) (hi : a+n≤sp+k.gap+192) : m.accessible a n true :=
  accessible_mono _ e.stack lo (by have := e.lo;omega)

theorem Space.pass (e : Space k sp m) (f : MemFrame m m' rs) (sep : Outside 0x200000 0x27db0 rs) :
    Space k sp m' :=
  ⟨e.lo,e.hi,e.al,(f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.input,
    e.const.pass f sep⟩

theorem Space.min (e : Space k sp m) : src+96≤sp-12160 := by
  have := e.lo
  unfold bssEnd inputBase inputSize at this;unfold src;omega

theorem space (d : Shape k) (hb : b.Valid) (r : AtSet b op set xs s) :
    ∃ sp, Space k sp s.mem ∧ s.regs 4 = BitVec.ofNat 64 (sp+k.gap) := by
  let a := (b.raw.regs 4).toNat
  obtain ⟨lo,hi,al⟩ := hb
  obtain ⟨_,gap,ag⟩ := d.gap
  have stk := stack_range s.mem a r.regs lo hi
  change bssEnd+stackSize ≤ a at lo
  change a < 2^47 at hi
  change a%16 = 0 at al
  unfold stackSize at lo
  let sp := a-224-k.gap
  have add : sp+k.gap = a-224 := Nat.sub_add_cancel (by omega)
  refine ⟨sp,⟨by omega,by omega,by omega,accessible_mono _ stk (by unfold stackSize;omega)
    (by unfold stackSize;omega),accessible_mono _ r.buffer (by omega) (by decide),constantsAt r⟩,?_⟩
  rw [r.sp,add]
  unfold a
  bv_omega

theorem inputs (d : Shape k) (sk prf pk : Bytes) (h1 : sk.length = k.n) (h2 : prf.length = k.n)
    (h3 : pk.length = k.n) (r : AtSet b op set (sk ++ prf ++ pk) s) : Data k s.mem sk prf pk := by
  have up := d.size.2
  have e := r.payload (by simp [h1,h2,h3,inputSize];omega)
  simp only [List.length_append,h1,h2,h3] at e
  rw [out_join _ src (k.n+k.n) k.n,out_join _ src k.n k.n] at e
  have eq (a b c d : Bytes) (ha : a.length = c.length) (he : a++b=c++d) :
      a = c ∧ b = d := List.append_inj he ha
  obtain ⟨left,right⟩ := eq _ _ _ _ (by simp [h1,h2,out_len]) e
  obtain ⟨l,r⟩ := eq _ _ _ _ (by rw [out_len,h1]) left
  exact ⟨l,r,by rw [Nat.two_mul];exact right⟩


def initOut (k : Variant) (m : Memory) (sp : Nat) :=
  if k.n=16 then
    let r := m.writeLE (sp+k.gap+48) 16 0
    let r := r.writeLE (sp+k.gap+32) 16 0
    let r := r.writeLE (sp+k.gap+16) 16 0
    let r := r.writeLE (sp+k.gap) 16 0
    let r := r.writeLE (sp+k.gap+144) 16 0
    r.writeLE (sp+k.gap+128) 16 0
  else m

def apiMem (r : Row) (m : Memory) (sp : Nat) : Memory :=
  let m' := (initOut r.k m sp).writeLE (sp+r.k.gap-8) 8 r.apiRet
  let m' := m'.writeLE (sp+r.k.frame) r.k.n (m.readLE src r.k.n)
  m'.writeLE (sp+r.k.frame-8) 8 r.k.wrapRet


end Sha.Gen
end HarnessX86.Process
