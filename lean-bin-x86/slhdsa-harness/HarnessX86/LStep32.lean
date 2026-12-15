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

theorem write32 : Write l32 := by
  intro s z i hi pc r ly lt small hs ha hne hw hr
  simp only [Shape.n,Shape.l,Shape.sigLen,Shape.buf,Shape.slot,Keys.Variant.l,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,here,source,loading,Nat.reduceEqDiff,ite_true,ite_false] at hi pc r lt small hs ha hne hw hr
  obtain ⟨h4,h14,h15,h13,h6,h0,h2,h12,h3,v,u⟩ := r
  clear v u
  change ReachesRet image (BitVec.ofNat 64 (if i+1=67 then 2193294 else 2193136)) s _
  janus64_run until [0x21778e,0x2176f0]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨?_,?_⟩
    · simp [loading,here,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceAdd,Nat.reduceMul,setRegF,setXmmF]
      all_goals first | assumption | bv_omega
    · dsimp only
      have by' : revBytesNat 4 z.kp<4294967296 := rev_bound _ _
      simp only [Nat.mod_eq_of_lt by',
        Nat.mod_eq_of_lt (show 16777216*i<4294967296 by omega)]
      rw [show z.sp+i*32*2+168=here l32 z i by simp [here,Shape.buf,l32];omega]
      have loc : ∀ k : Nat,z.sp+i*32*2+(168+k)=here l32 z i+k := by
        intro k;unfold here;change _=z.sp+168+64*i+k;omega
      rw [loc 1,loc 9,loc 10,loc 14,loc 18,loc 22,loc 38,loc 54,loc 55,loc 58,loc 62,show z.sig+(i*32+16)=z.sig+i*32+16 by omega] <;> rfl

end Sha.Recover
end HarnessX86.Process
