import HarnessX86.DSchedule
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

theorem step218c20 : W32.Step sch218c20 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch218c20] at pc ix pa ⊢
  janus64_run until [0x218c73,0x218c20]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 144 = a + 4 * i by omega,
          show sp + i * 4 + 84 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 136 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 80 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 116 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step225922 : W32.Step sch225922 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch225922] at pc ix pa ⊢
  janus64_run until [0x22597a,0x225922]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 336 = a + 4 * i by omega,
          show sp + i * 4 + 276 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 328 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 272 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 308 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step20e720 : W32.Step sch20e720 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch20e720] at pc ix pa ⊢
  janus64_run until [0x20e765,0x20e720]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 96 = a + 4 * i by omega,
          show sp + i * 4 + 36 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 88 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 32 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 68 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

end Sha
end HarnessX86.Process
