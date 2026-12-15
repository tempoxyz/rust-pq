import HarnessX86.LNode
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

theorem into16 : Into l16 := by
  intro s z pc h4 g hp hh hi hw he hl
  simp [held,lengths,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceAdd,Nat.reduceMul] at g pc hi hw he hl ⊢
  obtain ⟨h3,h15,h13⟩ := g
  janus64_run until [0x20abe3,0x20ac3f]
  · bv_omega
  simp [pathRegs,node,initMem,Shape.n,Shape.l,Keys.Variant.l,Keys.Variant.n,setRegF,
    h4,h15]
  all_goals repeat' apply And.intro
  all_goals first | assumption | (bv_omega;done) | skip
  rw [ite_eq_right (by omega : ¬(35+z.hp)*16<576)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,BitVec.toNat_sub]
  omega

end Sha.Recover
end HarnessX86.Process
