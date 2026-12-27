import HarnessX86.LFold
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

def saveTree (r : Shape) (z : Args) (m : Memory) :=
  if r.n=16 then m else m.writeLE (z.sp+(if r.n=24 then 16 else 32)) 8 (revBytesNat 8 z.tree)

def held (r : Shape) (z : Args) (s : State) :=
  s.regs r.sr=BitVec.ofNat 64 z.sig ∧ s.regs r.kr=BitVec.ofNat 64 z.kp ∧
  (r.n=16 → s.regs 13=BitVec.ofNat 64 (r.sigLen z))

def toHash (r : Shape) (z : Args) (s : State) :=
  held r z s ∧ s.regs 5=BitVec.ofNat 64 z.layer ∧
  s.regs r.ctx=BitVec.ofNat 64 z.seed ∧ s.regs r.blocks=BitVec.ofNat 64 (z.sp+r.buf)

theorem held.pass (h : Real r) (h0 : held r z s) (g : saved s t) : held r z t := by
  rcases h with rfl|rfl|rfl <;>
    simp only [held,l16,l24,l32,g.r3,g.r14,g.r15,g.r13] <;> exact h0

theorem toHash.pass (h : Real r) (u : toHash r z s) (g : saved s t) : toHash r z t := by
  refine ⟨held.pass h u.1 g,g.r5.trans u.2.1,?_,?_⟩
  · rw [← u.2.2.1];rcases h with rfl|rfl|rfl
    · exact g.r12
    · exact g.r14
    · exact g.r13
  · rw [← u.2.2.2];rcases h with rfl|rfl|rfl
    · exact g.r14
    · exact g.r13
    · exact g.r12

def Batch (r : Shape) :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 r.done → loading r z s r.l →
    z.layer<2^32 → z.tree<2^64 → z.seed+(96+r.n)≤2^47 → ptr<2^47 →
    8≤z.sp → z.sp+r.frame+20≤2^47 → s.mem.accessible (z.sp-8) (8+r.frame+20) true →
    s.mem.readLE (z.sp+r.frame) 8=z.seed → s.mem.readLE (z.sp+r.vec+8) 8=ptr →
    s.mem.readLE (z.sp+r.vec+16) 8=r.l →
    ReachesRet image (BitVec.ofNat 64 r.q.code.entry) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.seed+Seed.smallAt r.n) ∧
      t.regs 6=BitVec.ofNat 64 (z.sp+r.buf) ∧ t.regs 2=BitVec.ofNat 64 r.l ∧
      t.regs 1=BitVec.ofNat 64 ptr ∧ t.regs 8=BitVec.ofNat 64 r.l ∧ t.regs 9=0x200494#64 ∧
      t.mem=((saveTree r z s.mem).writeLE z.sp 8 67).writeLE (z.sp-8) 8 r.after ∧ toHash r z t

theorem batch16 : Batch l16 := by
  intro s z ptr pc r ly tr sb hp lo hi hw ctx pd ln
  simp only [loading,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceAdd,Nat.reduceMul,Nat.reduceEqDiff,ite_true,ite_false] at r pc sb hi hw ctx pd ln ⊢
  obtain ⟨h4,h3,h15,h12,h7,_,_,_,_,v,_⟩ := r
  have h13 := (v trivial).2
  janus64_run until [0x20a480]
  simp [saveTree,toHash,held,Shape.n,Shape.buf,Shape.sigLen,Shape.l,Keys.Variant.n,Keys.Variant.l,
    Seed.smallAt,setRegF,h3,h15,h13]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem batch24 : Batch l24 := by
  intro s z ptr pc r ly tr sb hp lo hi hw ctx pd ln
  simp only [loading,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l24,Keys.q24,Portable.b24,Nat.reduceAdd,Nat.reduceMul,Nat.reduceEqDiff,ite_true,ite_false] at r pc sb hi hw ctx pd ln ⊢
  obtain ⟨h4,h15,h3,h14,h7,_,_,_,_,v,_⟩ := r
  janus64_run until [0x210890]
  simp [saveTree,toHash,held,Shape.n,Shape.buf,Shape.sigLen,Shape.l,Keys.Variant.n,Keys.Variant.l,
    Seed.smallAt,setRegF,h15,h3]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem batch32 : Batch l32 := by
  intro s z ptr pc r ly tr sb hp lo hi hw ctx pd ln
  simp only [loading,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceAdd,Nat.reduceMul,Nat.reduceEqDiff,ite_true,ite_false] at r pc sb hi hw ctx pd ln ⊢
  obtain ⟨h4,h14,h15,h13,h6,_,_,_,_,v,_⟩ := r
  janus64_run until [0x216ff0]
  simp [saveTree,toHash,held,Shape.n,Shape.buf,Shape.sigLen,Shape.l,Keys.Variant.n,Keys.Variant.l,
    Seed.smallAt,setRegF,h14,h15]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem batch (h : Real r) : Batch r := by
  rcases h with rfl|rfl|rfl
  · exact batch16
  · exact batch24
  · exact batch32

end Sha.Recover
end HarnessX86.Process
