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

theorem round2060c0 : W32.Body rd2060c0 := by
  intro s sp p i v key msg pc h4 ix hv hi pa hs hw hk vk vm
  rcases v with ⟨a,b,c,d,e,f,g,h⟩
  simp only [rd2060c0,W32.inRegs] at hv pc ix pa ⊢
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := hv
  janus64_run until [0x20614f,0x2060c0]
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
      rw [vk,show sp + (4 * i + 544) = p + 4 * i by omega,vm]
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,← W32.ch_eq,← W32.maj_eq,
        Spec.SHA256.bsig0,Spec.SHA256.bsig1,W32.rol10,W32.rol19,W32.rol30,W32.rol7,W32.rol21,W32.rol26]
      try rw [BitVec.xor_comm c b,BitVec.and_comm c b]
      try rw [rev3 (a.rotateRight 2)]
      rw [rev3 (e.rotateRight 6)]
      simp only [BitVec.add_assoc,BitVec.add_comm,addRep]

theorem round2118c0 : W64.Body rd2118c0 := by
  intro s sp p i v key msg pc h4 ix hv hi pa hs hw hk vk vm
  rcases v with ⟨a,b,c,d,e,f,g,h⟩
  simp only [rd2118c0,W64.inRegs] at hv pc ix pa ⊢
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := hv
  janus64_run until [0x211961,0x2118c0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [setRegF,Nat.mul_add,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · intro j k hk'
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hk'
      rcases hk' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
    all_goals simp (config := {decide := true}) only [setRegF,ite_false,ite_true,W64.turn]
    all_goals
      rw [Nat.add_comm 0x2008a0] at vk
      rw [vk,show sp + (8 * i + 696) = p + 8 * i by omega,vm]
      simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,← W64.ch_eq,← W64.maj_eq,
        Spec.SHA512.bsig0,Spec.SHA512.bsig1,W64.rol25,W64.rol30,W64.rol36,W64.rol23,W64.rol46,W64.rol50]
      try rw [rev3 (a.rotateRight 28)]
      rw [rev3 (e.rotateRight 14)]
      simp only [BitVec.add_assoc,BitVec.add_comm,addRep]

theorem round20b2e0 : W32.Body rd20b2e0 := by
  intro s sp p i v key msg pc h4 ix hv hi pa hs hw hk vk vm
  rcases v with ⟨a,b,c,d,e,f,g,h⟩
  simp only [rd20b2e0,W32.inRegs] at hv pc ix pa ⊢
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := hv
  janus64_run until [0x20b36f,0x20b2e0]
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
      rw [vk]
      have val : ∀ j, j=p+4*i → s.mem.readLE j 4=msg.toNat := fun j eq => eq.symm ▸ vm
      simp (disch := omega) only [val]
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,← W32.ch_eq,← W32.maj_eq,
        Spec.SHA256.bsig0,Spec.SHA256.bsig1,W32.rol10,W32.rol19,W32.rol30,W32.rol7,W32.rol21,W32.rol26]
      try rw [BitVec.xor_comm c b,BitVec.and_comm c b]
      try rw [rev3 (a.rotateRight 2)]
      rw [rev3 (e.rotateRight 6)]
      simp only [BitVec.add_assoc,BitVec.add_comm,addRep]

end Sha
end HarnessX86.Process
