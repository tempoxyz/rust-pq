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

theorem write16 : Write l16 := by
  intro s z i hi pc r ly lt small hs ha hne hw hr
  simp only [Shape.n,Shape.l,Shape.sigLen,Shape.buf,Shape.slot,Keys.Variant.l,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,here,source,loading,Nat.reduceEqDiff,ite_true,ite_false] at hi pc r lt small hs ha hne hw hr
  obtain ⟨h4,h3,h15,h12,h7,h1,h6,h14,h2,v,u⟩ := r
  obtain ⟨vx,h13⟩ := v trivial
  change ReachesRet image (BitVec.ofNat 64 (if i+1=35 then 2140947 else 2140832)) s _
  janus64_run until [0x20ab13,0x20aaa0]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨?_,?_⟩
    · simp [loading,here,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceAdd,Nat.reduceMul,setRegF,setXmmF]
      all_goals first | assumption | bv_omega
    · dsimp only
      have by' : revBytesNat 4 z.kp<4294967296 := rev_bound _ _
      simp only [Nat.mod_eq_of_lt by',
        Nat.mod_eq_of_lt (show 16777216*i<4294967296 by omega)]
      rw [show z.sp+i*16*4+104=here l16 z i by simp [here,Shape.buf,l16];omega]
      have loc : ∀ k : Nat,z.sp+i*16*4+(104+k)=here l16 z i+k := by
        intro k;unfold here;change _=z.sp+104+64*i+k;omega
      rw [loc 1,loc 9,loc 10,loc 14,loc 18,loc 22,loc 38,loc 39,loc 54,loc 62] <;> rfl

end Sha.Recover
end HarnessX86.Process
