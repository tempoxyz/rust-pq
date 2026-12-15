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

variable {l : Loop}

theorem repeat_next {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n+1) x = Nat.repeat f n (f x) := by
  induction n with
  | zero => rfl
  | succ n h => rw [repeat_step,h,repeat_step f n (f x)]

namespace W32
open Spec.SHA256 (Word schedule scheduleStep blockWords)

theorem Step.run (st : Step l) (pa : sp+l.up=a+l.down) (hs : a+256≤2^47)
    (left : Nat) (hpos : 0<left) (ws : List Word) (hi : 16≤ws.length) (eq : ws.length+left=64)
    (pc : s.rip=BitVec.ofNat 64 l.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs l.idx=BitVec.ofNat 64 ws.length) (hw : s.mem.accessible a 256 true)
    (b : Bank s.mem a ws) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs l.idx=64#64 ∧ stable l.live s t ∧
      MemFrame s.mem t.mem [(a+64,a+256)] ∧ Bank t.mem a (Nat.repeat scheduleStep left ws) := by
  induction left generalizing s ws with
  | zero => omega
  | succ left ih =>
    refine chain (st s sp a ws.length _ _ _ _ pc h4 ix hi (by omega) pa hs hw
      (b (ws.length-15) (by omega)) (b (ws.length-2) (by omega))
      (b (ws.length-16) (by omega)) (b (ws.length-7) (by omega))) ?_
    rintro t tp ⟨t4,ti,g,m⟩
    have h : (scheduleStep ws).length=ws.length+1 := by simp [scheduleStep]
    have a1 : Bank t.mem a (scheduleStep ws) := by
      rw [m]
      exact b.append _ (by decide)
    have f : MemFrame s.mem t.mem [(a+64,a+256)] := by
      rw [m]
      exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
    rw [repeat_next]
    by_cases e : left=0
    · have done : ws.length+1=64 := by omega
      rw [ite_eq_left done] at tp
      rw [done] at ti
      subst left
      exact ReachesRet.done tp ⟨t4,ti,g,f,a1⟩
    rw [ite_eq_right (by omega)] at tp
    refine (ih (by omega) (scheduleStep ws) (by omega) (by omega) tp t4 (by rw [h];exact ti)
      ((f.accessible _ _ _).trans hw) a1).mono ?_
    rintro u ⟨u4,ui,g2,f2,b2⟩
    exact ⟨u4,ui,g.trans g2,f.trans f2 (fun _ _ o => ⟨o,o⟩),b2⟩

theorem Step.correct (st : Step l) (pa : sp+l.up=a+l.down) (hs : a+256≤2^47)
    (pc : s.rip=BitVec.ofNat 64 l.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs l.idx=16#64) (hw : s.mem.accessible a 256 true)
    (b : Bank s.mem a (blockWords bs)) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs l.idx=64#64 ∧ stable l.live s t ∧
      MemFrame s.mem t.mem [(a+64,a+256)] ∧ Bank t.mem a (schedule bs) := by
  have h : (blockWords bs).length=16 := by simp [blockWords]
  exact st.run pa hs 48 (by decide) _ (by omega) (by omega) pc h4 (by rw [h];exact ix) hw b

end W32


namespace W64
open Spec.SHA512 (Word schedule scheduleStep blockWords)

theorem Step.run (st : Step l) (pa : sp+l.up=a+l.down) (hs : a+640≤2^47)
    (left : Nat) (hpos : 0<left) (ws : List Word) (hi : 16≤ws.length) (eq : ws.length+left=80)
    (pc : s.rip=BitVec.ofNat 64 l.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs l.idx=BitVec.ofNat 64 ws.length) (hw : s.mem.accessible a 640 true)
    (b : Bank s.mem a ws) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs l.idx=80#64 ∧ stable l.live s t ∧
      MemFrame s.mem t.mem [(a+128,a+640)] ∧ Bank t.mem a (Nat.repeat scheduleStep left ws) := by
  induction left generalizing s ws with
  | zero => omega
  | succ left ih =>
    refine chain (st s sp a ws.length _ _ _ _ pc h4 ix hi (by omega) pa hs hw
      (b (ws.length-15) (by omega)) (b (ws.length-2) (by omega))
      (b (ws.length-16) (by omega)) (b (ws.length-7) (by omega))) ?_
    rintro t tp ⟨t4,ti,g,m⟩
    have h : (scheduleStep ws).length=ws.length+1 := by simp [scheduleStep]
    have a1 : Bank t.mem a (scheduleStep ws) := by
      rw [m]
      exact b.append _ (by decide)
    have f : MemFrame s.mem t.mem [(a+128,a+640)] := by
      rw [m]
      exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
    rw [repeat_next]
    by_cases e : left=0
    · have done : ws.length+1=80 := by omega
      rw [ite_eq_left done] at tp
      rw [done] at ti
      subst left
      exact ReachesRet.done tp ⟨t4,ti,g,f,a1⟩
    rw [ite_eq_right (by omega)] at tp
    refine (ih (by omega) (scheduleStep ws) (by omega) (by omega) tp t4 (by rw [h];exact ti)
      ((f.accessible _ _ _).trans hw) a1).mono ?_
    rintro u ⟨u4,ui,g2,f2,b2⟩
    exact ⟨u4,ui,g.trans g2,f.trans f2 (fun _ _ o => ⟨o,o⟩),b2⟩

theorem Step.correct (st : Step l) (pa : sp+l.up=a+l.down) (hs : a+640≤2^47)
    (pc : s.rip=BitVec.ofNat 64 l.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs l.idx=16#64) (hw : s.mem.accessible a 640 true)
    (b : Bank s.mem a (blockWords bs)) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs l.idx=80#64 ∧ stable l.live s t ∧
      MemFrame s.mem t.mem [(a+128,a+640)] ∧ Bank t.mem a (schedule bs) := by
  have h : (blockWords bs).length=16 := by simp [blockWords]
  exact st.run pa hs 64 (by decide) _ (by omega) (by omega) pc h4 (by rw [h];exact ix) hw b

end W64

end Sha
end HarnessX86.Process
