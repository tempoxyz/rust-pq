import HarnessX86.LStep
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

theorem guard24 (s : State) (pc : s.rip=0x210f40#64) (h : s.regs 0≠s.regs 12) :
    ReachesRet image 0x210f49#64 s fun t => t.regs=s.regs ∧ t.mem=s.mem := by
  have n : s.regs 0-s.regs 12≠0#64 := by bv_omega
  janus64_run [n,h] until [0x210f49,0x211234]
  all_goals first | exact ⟨rfl,rfl⟩ | contradiction | bv_omega


private theorem writeChunk24 :
  ∀ (s : State) (z : Args) (i : Nat), i<l24.l →
    s.rip=0x210f49#64 → loading l24 z s i → z.layer<2^32 →
    i*l24.n<l24.sigLen z → l24.sigLen z<2^32 →
    z.sp+l24.slot≤2^47 → z.sig+l24.sigLen z≤2^47 →
    (z.sp+l24.slot≤z.sig ∨ z.sig+l24.sigLen z≤z.sp) →
    s.mem.accessible (here l24 z i) 64 true → s.mem.accessible (source l24 z i) l24.n false →
    ReachesRet image (BitVec.ofNat 64 (if i+1=l24.l then l24.done else l24.start)) s fun t =>
      loading l24 z t (i+1) ∧
      t.mem=Keys.fillBlock l24.q s.mem (here l24 z i) (source l24 z i) z.address i 0 := by
  intro s z i hi pc r ly lt small hs ha hne hw hr
  simp only [Shape.n,Shape.l,Shape.sigLen,Shape.buf,Shape.slot,Keys.Variant.l,Keys.Variant.n,l24,Keys.q24,Portable.b24,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,here,source,loading,Nat.reduceEqDiff,ite_true,ite_false] at hi pc r lt small hs ha hne hw hr
  obtain ⟨h4,h15,h3,h14,h7,h1,h2,h12,h0,v,u⟩ := r
  have h13 := u trivial
  clear v u
  change ReachesRet image (BitVec.ofNat 64 (if i+1=51 then 2166700 else 2166592)) s _
  janus64_run until [0x210fac,0x210f40]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨?_,?_⟩
    · simp [loading,here,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l24,Keys.q24,Portable.b24,Nat.reduceAdd,Nat.reduceMul,setRegF,setXmmF]
      all_goals first | assumption | bv_omega
    · dsimp only
      have by' : revBytesNat 4 z.kp<4294967296 := rev_bound _ _
      simp only [Nat.mod_eq_of_lt by',
        Nat.mod_eq_of_lt (show 16777216*i<4294967296 by omega)]
      simp only [show z.sig+(i*24+16)=z.sig+i*24+16 by omega] <;> rfl

theorem write24 : Write l24 := by
  intro s z i hi pc reg ly lt small hs ha hne hw hr
  have a : s.regs 0=BitVec.ofNat 64 (l24.sigLen z) := reg.2.2.2.2.2.2.2.2.1
  have b : s.regs 12=BitVec.ofNat 64 (i*l24.n) := reg.2.2.2.2.2.2.2.1
  refine chain (guard24 s pc (by rw [a,b];bv_omega)) ?_
  rintro t tp ⟨g,m⟩
  rw [← m] at hw hr ⊢
  refine writeChunk24 t z i hi tp ?_ ly lt small hs ha hne hw hr
  unfold loading at reg ⊢
  rw [g]
  exact ⟨reg.1,reg.2.1,reg.2.2.1,reg.2.2.2.1,reg.2.2.2.2.1,reg.2.2.2.2.2.1,reg.2.2.2.2.2.2.1,
    reg.2.2.2.2.2.2.2.1,reg.2.2.2.2.2.2.2.2.1,by intro hn;exact False.elim ((show l24.n≠16 by decide) hn),reg.2.2.2.2.2.2.2.2.2.2⟩

end Sha.Recover
end HarnessX86.Process
