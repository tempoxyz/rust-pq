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

theorem into32 : Into l32 := by
  intro s z pc h4 g hp hh hi hw he hl
  simp [held,lengths,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceAdd,Nat.reduceMul] at g pc hi hw he hl ⊢
  obtain ⟨h14,h15⟩ := g
  janus64_run until [0x21797f,0x217a38]
  · bv_omega
  simp [pathRegs,node,initMem,Shape.n,Shape.l,Keys.Variant.l,Keys.Variant.n,setRegF,
    h4,h15,fourWords,Nat.add_assoc]
  all_goals repeat' apply And.intro
  all_goals first | assumption | (bv_omega;done) | skip
  · simp only [show ∀ a, s.mem.readLE a 8%18446744073709551616=s.mem.readLE a 8 from
      fun a => Nat.mod_eq_of_lt (readLE_lt _ _ _)]
  · rw [Nat.mod_eq_of_lt (by omega : z.hp<4294967296),ite_eq_right (by omega : ¬(67+z.hp)*32<2176)]
    congr 1
    simp only [BitVec.toNat_ofNat]
    omega

end Sha.Recover
end HarnessX86.Process
