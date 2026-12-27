import HarnessX86.APrepare
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize

/-- At the exit of all six signers the same three byte ranges are
concatenated. Locations vary with register allocation; zero here means
that the value isn't needed in that register file. -/
structure Args where
  sp : Nat
  fl : Nat
  fp : Nat
  hl : Nat
  hp : Nat
  out : Nat

structure Places where
  fl : Nat
  fp : Nat
  hl : Nat
  hp : Nat
  out : Nat

structure J where
  n : Nat
  save : Nat
  vec : Nat
  r : Nat
  entry : Nat
  first : Nat
  nextF : Nat
  copyF : Nat
  nextH : Nat
  copyH : Nat
  finish : Nat
  lr : Nat
  cr : Nat
  mem : Places
  pre : Places
  mid : Places
  wait : Places
  last : Places
  exit : Places

abbrev k16 : J :=
  ⟨16,824,160,48,0x21973f,0x219782,0x21a35c,0x2197d4,0x21a394,0x21980c,0x219829,15,13,
   ⟨0,0,0,41,449⟩,⟨3,5,14,0,0⟩,⟨3,5,14,0,0⟩,⟨3,0,14,0,0⟩,⟨0,0,14,0,0⟩,⟨0,0,14,0,3⟩⟩
abbrev k24 : J :=
  ⟨24,888,224,768,0x21d1e8,0x21d22b,0x21df29,0x21d28e,0x21df64,0x21d2c9,0x21d2e6,15,12,
   ⟨0,0,0,9,505⟩,⟨3,5,14,0,0⟩,⟨3,5,14,0,0⟩,⟨3,0,14,0,0⟩,⟨0,0,14,0,0⟩,⟨0,0,14,0,3⟩⟩
abbrev k32 : J :=
  ⟨32,1016,208,880,0x220afc,0x220b3f,0x221862,0x220ba7,0x22189d,0x220bd9,0x220bf7,15,13,
   ⟨0,793,0,1,0⟩,⟨3,0,14,0,5⟩,⟨3,0,14,0,5⟩,⟨3,0,14,0,5⟩,⟨0,0,14,0,5⟩,⟨0,0,14,0,5⟩⟩
abbrev s16 : J :=
  ⟨16,9128,544,528,0x206302,0x206345,0x20782a,0x2063a4,0x207865,0x2063d2,0x2063f4,15,14,
   ⟨169,89,0,0,281⟩,⟨0,0,3,5,0⟩,⟨13,0,3,5,0⟩,⟨13,0,3,5,0⟩,⟨0,0,3,5,0⟩,⟨0,0,3,0,0⟩⟩
abbrev s24 : J :=
  ⟨24,9128,544,400,0x20c8f8,0x20c93b,0x20df61,0x20c9ac,0x20dfa4,0x20c9dc,0x20c9f8,14,12,
   ⟨89,81,0,33,225⟩,⟨0,0,3,0,0⟩,⟨5,0,3,0,0⟩,⟨5,0,3,0,13⟩,⟨0,0,3,0,13⟩,⟨0,0,3,0,13⟩⟩
abbrev s32 : J :=
  ⟨32,9208,624,592,0x213eb3,0x213ef6,0x214621,0x213f6b,0x21465c,0x213f9e,0x213fba,14,12,
   ⟨97,137,49,0,313⟩,⟨0,0,0,3,0⟩,⟨5,0,0,3,13⟩,⟨5,0,0,3,13⟩,⟨0,0,5,3,13⟩,⟨0,0,5,0,13⟩⟩
abbrev J.frame (v : J) := v.save+56
abbrev pushes := [3,12,13,14,15,5]

open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def reg (s : State) (r val : Nat) := r=0 ∨ s.regs r=BitVec.ofNat 64 val
def live (d : Places) (z : Args) (s : State) :=
  reg s d.fl z.fl ∧ reg s d.fp z.fp ∧ reg s d.hl z.hl ∧ reg s d.hp z.hp ∧ reg s d.out z.out

def slot (m : Memory) (sp i val : Nat) := i=0 ∨ m.readLE (sp+(i-1)) 8=val
def fields (v : J) (z : Args) (m : Memory) :=
  slot m z.sp v.mem.fl z.fl ∧ slot m z.sp v.mem.fp z.fp ∧ slot m z.sp v.mem.hl z.hl ∧
  slot m z.sp v.mem.hp z.hp ∧ slot m z.sp v.mem.out z.out

def work (v : J) (z : Args) (origin : Nat) :=
  [(z.sp-120,z.sp),(z.sp+v.vec,z.sp+v.vec+24),(Arena.base+origin,cursor+8)]

structure Size (v : J) (z : Args) : Prop where
  fors : v.n≤z.fl
  ht : 8≤z.hl
  sum : v.n+z.fl+z.hl≤50000

structure Env (v : J) (z : Args) (origin : Nat) (m : Memory) : Prop extends Size v z where
  lo : bssEnd+120 ≤ z.sp
  al : z.sp%16=0
  out : z.sp+v.frame ≤ z.out
  hi : z.out+24 ≤ 2^47
  wr : m.accessible (z.sp-120) (120+v.frame) true
  writeOut : m.accessible z.out 24 true
  fbot : Arena.base ≤ z.fp
  ftop : z.fp+z.fl ≤ Arena.base+origin
  hbot : Arena.base ≤ z.hp
  htop : z.hp+z.hl ≤ Arena.base+origin
  fixed : fields v z m
  room : origin+200000≤limit

structure Layout (v : J) : Prop where
  dim : 8≤v.n ∧ v.vec+24≤v.save ∧ v.r+v.n≤v.save
  rets : v.first<2^47 ∧ v.nextF<2^47 ∧ v.copyF<2^47 ∧ v.nextH<2^47 ∧ v.copyH<2^47
  keep : ∀ s t, saved s t → t.regs v.lr=s.regs v.lr ∧ t.regs v.cr=s.regs v.cr ∧
    ∀ z, (live v.pre z s → live v.pre z t) ∧ (live v.mid z s → live v.mid z t) ∧
      (live v.wait z s → live v.wait z t) ∧ (live v.last z s → live v.last z t) ∧
      (live v.exit z s → live v.exit z t)
  data : ∀ (z : Args) off m m1, bssEnd+120≤z.sp → MemFrame m m1 (work v z off) → fields v z m →
    fields v z m1 ∧ outBytes m1 (z.sp+v.r) v.n=outBytes m (z.sp+v.r) v.n

theorem fieldAcross (f : MemFrame m m1 (work v z off)) (h : slot m z.sp i x)
    (safe : i=0 ∨ Outside (z.sp+(i-1)) 8 (work v z off)) : slot m1 z.sp i x := by
  rcases safe with rfl | safe
  · exact Or.inl rfl
  · unfold slot at h ⊢;rw [f.readLE _ _ safe];exact h

macro "js_layout " v:term : tactic => `(tactic| (
  refine ⟨by decide,by decide,?_,?_⟩
  · intro s t k
    simp [live,reg,k.r3,k.r5,k.r12,k.r13,k.r14,k.r15]
  · intro z o m m1 lo f e
    have := Append.consts.2.2.1
    obtain ⟨a,b,c,d,g⟩ := e
    refine ⟨⟨fieldAcross f a ?_,fieldAcross f b ?_,fieldAcross f c ?_,fieldAcross f d ?_,
      fieldAcross f g ?_⟩,bytes_frame f _ _ ?_⟩ <;> simp [work,$v:term] <;> omega))

theorem layout_k16 : Layout k16 := by js_layout k16
theorem layout_k24 : Layout k24 := by js_layout k24
theorem layout_k32 : Layout k32 := by js_layout k32
theorem layout_s16 : Layout s16 := by js_layout s16
theorem layout_s24 : Layout s24 := by js_layout s24
theorem layout_s32 : Layout s32 := by js_layout s32
end Serialize
end HarnessX86.Process
