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

theorem latch32 : Latch l32 := by
  intro s z i idx cur pc h4 r b hi hh jb hs al hw res
  simp [pending,result,pathBook,Shape.n,Shape.l,Shape.buf,Keys.Variant.l,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceAdd,Nat.reduceMul] at pc r b hs hw res
  obtain ⟨h5,h15,h14,h13,h3,h12⟩ := r
  obtain ⟨_,_,bound,_⟩ := b
  obtain ⟨v,hv,lv,rfl⟩ := res
  obtain ⟨a,b,c,e,f,g,h,j⟩ := W64.bank_eight hv lv
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c e f g h j
  change ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then 0x217a38 else 0x21797f)) s _
  janus64_run until [0x217a38,0x21797f]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    refine ⟨?_,?_,?_⟩
    · simp [pathRegs,Shape.n,Shape.l,Keys.Variant.l,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceAdd,Nat.reduceMul,setRegF]
      all_goals first | assumption | bv_omega
    · simp only [node,Shape.n,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceEqDiff,ite_false]
      rw [Thash.hash_prefix v 3 (by omega),
        Thash.hash_prefix v 2 (by omega),
        Thash.hash_prefix v 1 (by omega),
        Thash.hash_prefix v 0 (by omega)]
      simp [setRegF,Thash.wordBE,show ∀ n,revBytesNat 8 n%18446744073709551616=revBytesNat 8 n from fun n => Nat.mod_eq_of_lt (rev_bound 8 n)]
    · exact MemFrame.refl _ _

end Sha.Recover
end HarnessX86.Process
