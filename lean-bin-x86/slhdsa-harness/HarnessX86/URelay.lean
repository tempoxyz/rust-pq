import HarnessX86.UConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}
open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run)
variable {v : List Word} {o target : Nat}

def roll (m : Memory) (sp o : Nat) :=
  let r := m.writeLE (sp+48) 16 (m.readLE (sp+(o+48)) 16)
  let r := r.writeLE (sp+32) 16 (m.readLE (sp+(o+32)) 16)
  let r := r.writeLE (sp+16) 16 (m.readLE (sp+(o+16)) 16)
  r.writeLE sp 16 (m.readLE (sp+o) 16)

theorem roll_ok (m : Memory) (sp o : Nat) :
    MemFrame m (roll m sp o) [(sp,sp+64)] ∧ outBytes (roll m sp o) sp 64=outBytes m (sp+o) 64 := by
  unfold roll
  constructor
  · iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  rw [out_join _ sp 48 16,out_join _ sp 32 16,out_join _ sp 16 16]
  simp (disch := omega) only [out_store,out_stable]
  rw [out_join m (sp+o) 48 16,out_join m (sp+o) 32 16,out_join m (sp+o) 16 16]
  simp only [out_read,Nat.add_assoc]

def Carry (s t : State) := t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧
  t.regs 13=s.regs 13 ∧ t.regs 14=s.regs 14 ∧ t.regs 15=s.regs 15

theorem Carry.of_saved (h : saved s t) : Carry s t := ⟨h.r3,h.r5,h.r13,h.r14,h.r15⟩

theorem Carry.trans (a : Carry s t) (b : Carry t u) : Carry s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1,b.2.2.2.2.trans a.2.2.2.2⟩

def Relay (o pc ret i : Nat) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 pc → s.regs 4=BitVec.ofNat 64 sp →
    (i≠1 → s.regs 12=BitVec.ofNat 64 sp) → sp%16=0 → 8≤sp → sp+(o+64)≤2^47 →
    s.mem.accessible (sp-8) (o+72) true →
    ReachesRet image 0x211600#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=s.regs 15 ∧ t.regs 6=BitVec.ofNat 64 sp ∧
      t.regs 2=s.regs 14 ∧ t.regs 1=2304#64 ∧ t.regs 8=BitVec.ofNat 64 (128*i) ∧
      t.regs 12=BitVec.ofNat 64 sp ∧ Carry s t ∧ t.mem=(roll s.mem sp o).writeLE (sp-8) 8 ret

macro "hash_relay" : tactic => `(tactic| (
  intro s sp pc h4 h12 al lo hi hw
  first | (have hh := h12 (by decide);clear h12) | clear h12
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp only [Nat.reduceAdd] at hi hw
  janus64_run [al,align] until [0x211600]
  simp [Carry,setRegF,roll]
  all_goals repeat' first | assumption | constructor | bv_omega))

def LastRoll (o pc dst : Nat) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 pc → s.regs 4=BitVec.ofNat 64 sp →
    sp%16=0 → sp+(o+64)≤2^47 → s.mem.accessible sp (o+64) true →
    ReachesRet image (BitVec.ofNat 64 dst) s fun t =>
      t.regs=s.regs ∧ t.mem=roll s.mem sp o

macro "last_roll " dst:term : tactic => `(tactic| (
  intro s sp pc h4 al hi hw
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp only [Nat.reduceAdd] at hi hw
  janus64_run [al,align] until [$dst:term]
  all_goals rfl))

end Sha.Thash
end HarnessX86.Process
