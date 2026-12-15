import HarnessX86.EPlus
import HarnessX86.EStore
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

def make16 (m : Memory) (sp a : Nat) (v : List Spec.SHA256.Word) :=
  let m' := zeroBlocks m sp 4
  W32.writeState (m'.writeLE (sp+96) 16 (m.readLE a 16)) (sp+64) v

theorem make16_ok (m : Memory) (sp a : Nat) :
    MemFrame m (make16 m sp a (short (outBytes m a 16) 16)) [(sp,sp+112)] ∧
    Cached (make16 m sp a (short (outBytes m a 16) 16)) sp 16 (outBytes m a 16) := by
  unfold make16
  rw [zeroBlocks_ok]
  let r := (m.writeLE sp 64 0).writeLE (sp+96) 16 (m.readLE a 16)
  have f : MemFrame m r [(sp,sp+112)] := by
    unfold r
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have g := W32.writeState_frame r (sp+64) (short (outBytes m a 16) 16)
  refine ⟨f.trans g (by simp;intros;omega),out_len _ _ _,W32.state_ok _ _ _ (short_len _ _),
    fun h => (h rfl).elim,?_⟩
  change outBytes (W32.writeState r (sp+64) _) (sp+96) 16=_
  rw [bytes_frame g _ _ (by simp)]
  unfold r
  rw [out_store,out_read]


theorem emit218c20 (s : State) (sp : Nat) (v : List Spec.SHA256.Word) (pc : s.rip=0x218d83#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (al : sp%16=0) (lo : 0x1228dea≤sp) (hi : sp+144≤2^47)
    (hw : s.mem.accessible (sp+32) 112 true) (hr : s.mem.accessible 0x1228dda 16 false)
    (r : regs218c20 s v) :
    ReachesRet image 0x218dd1 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs=s.regs ∧
      t.mem=make16 s.mem (sp+32) 0x1228dda v := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  obtain ⟨r5,r11,r3,r9,r6,r15,r2,r0⟩ := r
  janus64_run [align,al] until [0x218dd1]
  simp only [trim32]
  rfl

theorem emit206030 (s : State) (sp : Nat) (v : List Spec.SHA256.Word) (pc : s.rip=0x206185#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (al : sp%16=0) (lo : 0x1228dea≤sp) (hi : sp+496≤2^47)
    (hw : s.mem.accessible (sp+124) 372 true) (hr : s.mem.accessible 0x1228dda 16 false)
    (r : regs206030 s v) :
    ReachesRet image 0x2061fe s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs=s.regs ∧
      t.mem=(make16 s.mem (sp+384) 0x1228dda v).writeLE (sp+124) 4 v[1]!.toNat := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  obtain ⟨r13,r5,r3,r14,r11,r15,r10,r8⟩ := r
  janus64_run [align,al] until [0x2061fe]
  simp only [trim32]
  iterate 7 rw [Janus.Arm64.Memory.writeLE_comm (a:=sp+124) _ _ _ (by omega)]
  rfl

theorem emit225922 (s : State) (sp : Nat) (v : List Spec.SHA256.Word) (pc : s.rip=0x225a71#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (al : sp%16=0) (lo : 0x1228dea≤sp) (hi : sp+272≤2^47)
    (hw : s.mem.accessible (sp+160) 112 true) (hr : s.mem.accessible 0x1228dba 16 false)
    (r : regs225922 s v) :
    ReachesRet image 0x225ae7 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs=s.regs ∧
      t.mem=make16 s.mem (sp+160) 0x1228dba v := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  obtain ⟨r11,r5,r13,r10,r8,r9,r6,r7⟩ := r
  janus64_run [align,al] until [0x225ae7]
  simp only [trim32]
  rfl

end Sha.Seed
end HarnessX86.Process
