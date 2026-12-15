import HarnessX86.EFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

def longSpace (sp : Nat) :=
  [(sp-8,sp),(sp+16,sp+24),(sp+32,sp+96),(sp+352,sp+480)]

def pad24 (m : Memory) (sp a : Nat) :=
  let r := zeroBlocks (zeroBlocks m (sp+32) 4) (sp+376) 6
  let r := r.writeLE (sp+472) 8 0
  let r := r.writeLE (sp+352) 16 (m.readLE a 16)
  let r := r.writeLE (sp+368) 8 (m.readLE (a+16) 8)
  r.writeLE (sp+16) 8 a

theorem pad24_ok (m : Memory) (sp a : Nat) (ha : a<2^47) :
    MemFrame m (pad24 m sp a) (longSpace sp) ∧
    (pad24 m sp a).readLE (sp+16) 8=a ∧
    outBytes (pad24 m sp a) (sp+352) 128=block (outBytes m a 24) 128 24 := by
  unfold pad24
  simp only [zeroBlocks_ok,Nat.reduceMul]
  refine ⟨?_,?_,?_⟩
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp [longSpace] <;> intros <;> omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [out_stable _ _ _ _ _ _ (by omega),out_join _ _ 24 104,out_join _ (sp+352) 16 8,
      out_join m a 16 8]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    rw [out_stable _ _ _ _ _ _ (by omega),out_store,out_store,
      out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega)]
    rw [out_join _ (sp+376) 96 8,out_store,out_stable _ _ _ _ _ _ (by omega),out_store,
      leZero,leZero,List.replicate_append_replicate,out_read,out_read]
    <;> rfl

theorem prepare24 (s : State) (sp a : Nat)
    (pc : s.rip=0x20e868#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h9 : s.regs 9=BitVec.ofNat 64 a) (ha : a+24≤2^47)
    (lo : 8≤sp) (hi : sp+480≤2^47) (al : sp%16=0)
    (ne : a+24≤sp ∨ sp+480≤a)
    (hw : s.mem.accessible (sp-8) 488 true) (hr : s.mem.accessible a 24 false) :
    ReachesRet image 0x211600 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+32) ∧
      t.regs 6=0x200348#64 ∧ t.regs 2=BitVec.ofNat 64 (sp+352) ∧
      t.regs 1=128#64 ∧ t.regs 8=0#64 ∧ saved s t ∧
      t.mem=(pad24 s.mem sp a).writeLE (sp-8) 8 0x20e902 := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x211600]
  all_goals try rw [Nat.mod_eq_of_lt (show a<2^64 by omega)]
  exact ⟨by bv_omega,by bv_omega,by bv_omega,by simp [saved,setRegF],rfl⟩


def pad32 (m : Memory) (sp a : Nat) :=
  let r := zeroBlocks (zeroBlocks m (sp+32) 4) (sp+384) 6
  let r := r.writeLE (sp+352) 16 (m.readLE a 16)
  let r := r.writeLE (sp+368) 16 (m.readLE (a+16) 16)
  r.writeLE (sp+16) 8 a

theorem pad32_ok (m : Memory) (sp a : Nat) (ha : a<2^47) :
    MemFrame m (pad32 m sp a) (longSpace sp) ∧
    (pad32 m sp a).readLE (sp+16) 8=a ∧
    outBytes (pad32 m sp a) (sp+352) 128=block (outBytes m a 32) 128 32 := by
  unfold pad32
  simp only [zeroBlocks_ok,Nat.reduceMul]
  refine ⟨?_,?_,?_⟩
  · iterate 5 apply memFrame_write_in _ _ _ _ (by simp [longSpace] <;> intros <;> omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [out_stable _ _ _ _ _ _ (by omega),out_join _ _ 32 96,out_join _ (sp+352) 16 16,
      out_join m a 16 16]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    rw [out_stable _ _ _ _ _ _ (by omega),out_store,out_store,
      out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega)]
    rw [out_store,leZero,out_read,out_read]
    <;> rfl

theorem prepare32 (s : State) (sp a : Nat)
    (pc : s.rip=0x214f18#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h9 : s.regs 9=BitVec.ofNat 64 a) (ha : a+32≤2^47)
    (lo : 8≤sp) (hi : sp+480≤2^47) (al : sp%16=0)
    (ne : a+32≤sp ∨ sp+480≤a)
    (hw : s.mem.accessible (sp-8) 488 true) (hr : s.mem.accessible a 32 false) :
    ReachesRet image 0x211600 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+32) ∧
      t.regs 6=0x200348#64 ∧ t.regs 2=BitVec.ofNat 64 (sp+352) ∧
      t.regs 1=128#64 ∧ t.regs 8=0#64 ∧ saved s t ∧
      t.mem=(pad32 s.mem sp a).writeLE (sp-8) 8 0x214fa7 := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x211600]
  all_goals try rw [Nat.mod_eq_of_lt (show a<2^64 by omega)]
  exact ⟨by bv_omega,by bv_omega,by bv_omega,by simp [saved,setRegF],rfl⟩

end Sha.Seed
end HarnessX86.Process
