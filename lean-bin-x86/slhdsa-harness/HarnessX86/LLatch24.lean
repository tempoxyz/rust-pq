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

theorem test24 (i h : Nat) (hi : i<h) (hh : h≤9) :
    (18446744073709551616 - (i*24%2^64+24)%18446744073709551616 + h*24)%18446744073709551616=0 ↔ i+1=h := by
  rw [Nat.mod_eq_of_lt (by omega : i*24<2^64),Nat.mod_eq_of_lt (by omega : i*24+24<18446744073709551616)]
  rw [show 18446744073709551616-(i*24+24)+h*24=18446744073709551616+(h-(i+1))*24 by omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : (h-(i+1))*24<18446744073709551616)]
  omega

theorem latch24 : Latch l24 := by
  intro s z i idx cur pc h4 r b hi hh jb hs al hw res
  simp [pending,result,pathBook,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l24,Keys.q24,Portable.b24,Nat.reduceAdd,Nat.reduceMul] at pc r b hs hw res
  obtain ⟨_,_,bound,_⟩ := b
  obtain ⟨v,hv,lv,rfl⟩ := res
  obtain ⟨a,b,c,e,f,g,h,j⟩ := W64.bank_eight hv lv
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c e f g h j
  change ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then 0x211212 else 0x21115e)) s _
  janus64_run until [0x211212,0x21115e]
  all_goals
    obtain ⟨h5,h3,h15,h14,h12,h13⟩ := r
    simp only [h14,BitVec.toNat_ofNat,test24 i z.hp hi hh] at hbr
    simp only [hbr,ite_true,ite_false] <;> apply ReachesRet.done rfl
    refine ⟨?_,?_,?_⟩
    · simp [pathRegs,Shape.n,Shape.l,Keys.Variant.l,Keys.Variant.n,l24,Keys.q24,Portable.b24,Nat.reduceAdd,Nat.reduceMul,setRegF,h5,h15,h14,h12,h13]
      all_goals first | assumption | bv_omega
    · simp only [node,Shape.n,Keys.Variant.n,l24,Keys.q24,Portable.b24,Nat.reduceEqDiff,ite_true,ite_false]
      rw [Thash.hash_prefix v 2 (by omega),
        Thash.hash_prefix v 1 (by omega),
        Thash.hash_prefix v 0 (by omega)]
      simp [setRegF,Thash.wordBE,show ∀ n,revBytesNat 8 n%18446744073709551616=revBytesNat 8 n from fun n => Nat.mod_eq_of_lt (rev_bound 8 n)]
    · exact MemFrame.refl _ _

end Sha.Recover
end HarnessX86.Process
