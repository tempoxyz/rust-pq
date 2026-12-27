import HarnessX86.OState64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S64
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

def testPC (pad : Bool) (off len : Nat) :=
  if off+(if pad then 129 else 256)≤len then header pad else lastPC pad

def carry (pad : Bool) (s : State) (sp a len off : Nat) :=
  regs pad s sp a len off ∧ (pad=false → s.regs 3=BitVec.ofNat 64 off)

def Latch (pad : Bool) :=
  ∀ (s : State) (sp a len off : Nat), s.rip=BitVec.ofNat 64 (back pad) →
    s.regs 4=BitVec.ofNat 64 sp → rel pad s sp a len off →
    off+128≤len → len<2^32 → sp%16=0 → sp+128≤2^47 → s.mem.accessible sp 128 true →
    ReachesRet image (BitVec.ofNat 64 (testPC pad off len)) s fun t =>
      carry pad t sp a len (off+128) ∧ t.mem=swapBank s.mem s.mem sp sp

theorem latch0 : Latch false := by
  intro s sp a len off pc h4 r ok sz al hi hw
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp [rel,back,testPC,header,lastPC] at pc r ⊢
  obtain ⟨h12,h15,h13,h14,h5⟩ := r
  janus64_run [align,al] until [0x211c50,0x211ca1]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    simp [carry,regs,swapBank,setRegF,h4,h12,h13,h14,h15] <;> bv_omega

theorem latch1 : Latch true := by
  intro s sp a len off pc h4 r ok sz al hi hw
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp [rel,back,testPC,header,lastPC] at pc r ⊢
  obtain ⟨h13,h5,h14,h12,h15⟩ := r
  janus64_run [align,al] until [0x211d60,0x211da4]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    simp [carry,regs,swapBank,setRegF,h4,h5,h12,h13,h14] <;> bv_omega

theorem latch (pad : Bool) : Latch pad := by cases pad;exact latch0;exact latch1

end Sha.Stream.S64
end HarnessX86.Process
