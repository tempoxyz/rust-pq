/- Byte-extraction loops used by inlined short SHAKE squeezes. -/
import HarnessX86.Stream
import HarnessX86.Pull
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Stream

def Pull (pc stop idx dst off n limit : Nat) : Prop :=
  ∀ (s : State) (sp i : Nat),
    s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 0 = BitVec.ofNat 64 i → s.regs idx = BitVec.ofNat 64 i → i < n →
    sp+limit ≤ 2^47 → s.mem.accessible sp limit true →
    ReachesRet image (BitVec.ofNat 64 (if i+1 = n then stop else pc)) s fun t =>
      Keep idx s t ∧ t.regs 0 = BitVec.ofNat 64 (i+1) ∧ t.regs idx = BitVec.ofNat 64 (i+1) ∧
      t.mem = copyMem s.mem (sp+dst+i) (sp+off+i) 1

theorem Pull.loop {pc stop idx dst off n limit : Nat} (step : Pull pc stop idx dst off n limit)
    (idx4 : 4 ≠ idx) (sep : dst+n ≤ off ∨ off+n ≤ dst) (sp : Nat) (hs : sp+limit ≤ 2^47) (k : Nat) :
    ∀ (s : State) (i : Nat), i+k = n →
      s.rip = BitVec.ofNat 64 (if i=n then stop else pc) →
      s.regs 4 = BitVec.ofNat 64 sp → s.regs 0 = BitVec.ofNat 64 i →
      s.regs idx = BitVec.ofNat 64 i → s.mem.accessible sp limit true →
      ReachesRet image (BitVec.ofNat 64 stop) s fun t =>
        Keep idx s t ∧ t.mem = copyMem s.mem (sp+dst+i) (sp+off+i) k := by
  induction k with
  | zero =>
    intro s i hi hp h4 h0 hidx hw
    rw [ite_eq_left (by omega : i = n)] at hp
    refine ReachesRet.done hp ⟨fun _ _ _ => rfl,?_⟩
    refine mem_ext rfl (fun x => ?_)
    exact (ite_eq_right (by omega)).symm
  | succ k ih =>
    intro s i hi hp h4 h0 hidx hw
    rw [ite_eq_right (by omega : i ≠ n)] at hp
    refine chain (step s sp i hp h4 h0 hidx (by omega) hs hw) ?_
    rintro t pt ⟨kt,t0,ti,mt⟩
    refine (ih t (i+1) (by omega) pt ((kt 4 (by decide) idx4).trans h4) t0 ti
      (by rw [mt];exact hw)).mono ?_
    rintro u ⟨ku,mu⟩
    refine ⟨kt.trans ku,?_⟩
    rw [mu,mt,← Nat.add_assoc (sp+dst) i,← Nat.add_assoc (sp+off) i,copyMore _ _ _ _ _ (by omega),
      Nat.add_comm 1 k]

macro "stream_pull " pc:num " until " stop:num " from " src:num " count " n:num : tactic => `(tactic| (
  intro s sp i p h4 h0 hi il hs hw
  have h8 := and_m8 i (by omega)
  have h7 := and_m7 i (by omega)
  janus64_run [h8,h7] until [$stop,$pc]
  all_goals
    first | rw [ite_eq_left (by omega : i+1 = $n)] | rw [ite_eq_right (by omega : i+1 ≠ $n)]
    refine ReachesRet.done rfl ⟨?_,rfl,rfl,?_⟩
    · intro r hr neq
      have bound : 3 ≤ r := by simp [live] at hr;omega
      simp [setRegF,neq,show r ≠ 0 by omega,show r ≠ 1 by omega,show r ≠ 2 by omega]
    · rw [show i%8+(8*(i/8)+(sp+$src)) = sp+$src+i by omega,copy_single]
      simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]))

end Stream
end HarnessX86.Process
