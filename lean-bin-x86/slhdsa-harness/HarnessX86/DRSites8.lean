import HarnessX86.DRoundAux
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

theorem round210bc0 : W32.Body rd210bc0 := by
  intro s sp p i v key msg pc h4 ix hv hi pa hs hw hk vk vm
  rcases v with ⟨a,b,c,d,e,f,g,h⟩
  simp only [rd210bc0,W32.inRegs] at hv pc ix pa ⊢
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := hv
  janus64_run until [0x210c50,0x210bc0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [setRegF,Nat.mul_add,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · intro j k hk'
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hk'
      rcases hk' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [setRegF,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    all_goals simp (config := {decide := true}) only [setRegF,ite_false,ite_true,W32.turn,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    all_goals
      rw [Nat.add_comm 0x2007a0] at vk
      rw [vk,show sp + (4 * i + 392) = p + 4 * i by omega,vm]
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,← W32.ch_eq,← W32.maj_eq,
        Spec.SHA256.bsig0,Spec.SHA256.bsig1,W32.rol10,W32.rol19,W32.rol30,W32.rol7,W32.rol21,W32.rol26]
      try rw [BitVec.xor_comm c b,BitVec.and_comm c b]
      try rw [rev3 (a.rotateRight 2)]
      rw [rev3 (e.rotateRight 6)]
      simp only [BitVec.add_assoc,BitVec.add_comm,addRep]

theorem round214380 : W32.Body rd214380 := by
  intro s sp p i v key msg pc h4 ix hv hi pa hs hw hk vk vm
  rcases v with ⟨a,b,c,d,e,f,g,h⟩
  simp only [rd214380,W32.inRegs] at hv pc ix pa ⊢
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := hv
  janus64_run until [0x214418,0x214380]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [setRegF,Nat.mul_add,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · intro j k hk'
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hk'
      rcases hk' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [setRegF,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    all_goals simp (config := {decide := true}) only [setRegF,ite_false,ite_true,W32.turn,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    all_goals
      rw [Nat.add_comm 0x2007a0] at vk
      rw [vk,show sp + (4 * i + 624) = p + 4 * i by omega,vm]
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,← W32.ch_eq,← W32.maj_eq,
        Spec.SHA256.bsig0,Spec.SHA256.bsig1,W32.rol10,W32.rol19,W32.rol30,W32.rol7,W32.rol21,W32.rol26]
      try rw [BitVec.xor_comm c b,BitVec.and_comm c b]
      try rw [rev3 (a.rotateRight 2)]
      rw [rev3 (e.rotateRight 6)]
      simp only [BitVec.add_assoc,BitVec.add_comm,addRep]

theorem round217350 : W32.Body rd217350 := by
  intro s sp p i v key msg pc h4 ix hv hi pa hs hw hk vk vm
  rcases v with ⟨a,b,c,d,e,f,g,h⟩
  simp only [rd217350,W32.inRegs] at hv pc ix pa ⊢
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := hv
  janus64_run until [0x2173df,0x217350]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [setRegF,Nat.mul_add,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · intro j k hk'
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hk'
      rcases hk' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [setRegF,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    all_goals simp (config := {decide := true}) only [setRegF,ite_false,ite_true,W32.turn,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    all_goals
      rw [Nat.add_comm 0x2007a0] at vk
      rw [vk,show sp + (4 * i + 392) = p + 4 * i by omega,vm]
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,← W32.ch_eq,← W32.maj_eq,
        Spec.SHA256.bsig0,Spec.SHA256.bsig1,W32.rol10,W32.rol19,W32.rol30,W32.rol7,W32.rol21,W32.rol26]
      try rw [BitVec.xor_comm c b,BitVec.and_comm c b]
      try rw [rev3 (a.rotateRight 2)]
      rw [rev3 (e.rotateRight 6)]
      simp only [BitVec.add_assoc,BitVec.add_comm,addRep]

end Sha
end HarnessX86.Process
