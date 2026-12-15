import HarnessX86.LPending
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
variable {j0 idx h : Nat}

theorem latch16 : Latch l16 := by
  intro s z i idx cur pc h4 r b hi hh jb hs al hw res
  simp [pending,result,pathBook,Shape.n,Shape.l,Shape.buf,Keys.Variant.l,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceAdd,Nat.reduceMul] at pc r b hs hw res
  obtain ⟨h5,h15,h3,h14,h12,h13⟩ := r
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  change ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then 0x20ac3f else 0x20abe3)) s _
  janus64_run [al,align] until [0x20ac3f,0x20abe3]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    refine ⟨?_,?_,?_⟩
    · simp [pathRegs,Shape.n,Shape.l,Keys.Variant.l,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceAdd,Nat.reduceMul,setRegF]
      all_goals first | assumption | bv_omega
    · simp only [node,Shape.n,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceEqDiff,ite_true]
      rw [out_store,out_read,res]
    · exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp [trail,l16,Shape.n,Keys.Variant.n,Keys.q16,Portable.b16];intros;omega)

end Sha.Recover
end HarnessX86.Process
