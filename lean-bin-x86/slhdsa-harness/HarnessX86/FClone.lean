import HarnessX86.FScope
import HarnessX86.RCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

open Recovery (CopyBlock)

def Again (f : F) (l : Lane) : Prop :=
  ∀ (s : State) (sp k : Nat), s.rip = BitVec.ofNat 64 l.first → s.regs 4 = BitVec.ofNat 64 sp →
    sp+f.bb+208 ≤ 2^47 → s.mem.accessible (sp+f.bb+200) 8 false →
    s.mem.readLE (sp+f.bb+200) 8 = k →
    ReachesRet image (BitVec.ofNat 64 l.three.head) s fun t =>
      Stream.Keep 15 s t ∧ t.regs 0 = BitVec.ofNat 64 k ∧ t.regs 15 = 0 ∧ t.mem = s.mem

def Next (l : Lane) : Prop :=
  ∀ (s : State), s.rip = BitVec.ofNat 64 l.three.done →
    ReachesRet image (BitVec.ofNat 64 l.four.head) s fun t =>
      Stream.Keep 15 s t ∧ t.regs 0 = s.regs 0 ∧ t.regs 15 = 0 ∧ t.mem = s.mem

macro "f_again " hd:num : tactic => `(tactic| (
  intro s sp k pc h4 hi hw h
  simp only [Nat.add_assoc,Nat.reduceAdd] at hi hw h
  janus64_run until [$hd]
  intro w _ ne
  simp [setRegF,ne]
  all_goals simp [Stream.live] at * <;> omega))

macro "f_next " hd:num : tactic => `(tactic| (
  intro s pc
  janus64_run until [$hd]
  intro w _ ne
  simp [setRegF,ne]))

theorem caf16L : CopyBlock f16L.two.done f16L.first f16.br f16.ar f16.bb f16.aa := by r_copy
theorem cbf16L : CopyBlock f16L.four.done f16L.second f16.ar f16.br f16.aa f16.bb := by r_copy
theorem againf16L : Again f16 f16L := by f_again 0x21b62d
theorem nextf16L : Next f16L := by f_next 0x21b73d
theorem caf16R : CopyBlock f16R.two.done f16R.first f16.br f16.ar f16.bb f16.aa := by r_copy
theorem cbf16R : CopyBlock f16R.four.done f16R.second f16.ar f16.br f16.aa f16.bb := by r_copy
theorem againf16R : Again f16 f16R := by f_again 0x21b6bd
theorem nextf16R : Next f16R := by f_next 0x21b7b9
theorem caf24L : CopyBlock f24L.two.done f24L.first f24.br f24.ar f24.bb f24.aa := by r_copy
theorem cbf24L : CopyBlock f24L.four.done f24L.second f24.ar f24.br f24.aa f24.bb := by r_copy
theorem againf24L : Again f24 f24L := by f_again 0x21ec4d
theorem nextf24L : Next f24L := by f_next 0x21ed5d
theorem caf24R : CopyBlock f24R.two.done f24R.first f24.br f24.ar f24.bb f24.aa := by r_copy
theorem cbf24R : CopyBlock f24R.four.done f24R.second f24.ar f24.br f24.aa f24.bb := by r_copy
theorem againf24R : Again f24 f24R := by f_again 0x21ecdd
theorem nextf24R : Next f24R := by f_next 0x21eddd
theorem caf32L : CopyBlock f32L.two.done f32L.first f32.br f32.ar f32.bb f32.aa := by r_copy
theorem cbf32L : CopyBlock f32L.four.done f32L.second f32.ar f32.br f32.aa f32.bb := by r_copy
theorem againf32L : Again f32 f32L := by f_again 0x22252d
theorem nextf32L : Next f32L := by f_next 0x22263d
theorem caf32R : CopyBlock f32R.two.done f32R.first f32.br f32.ar f32.bb f32.aa := by r_copy
theorem cbf32R : CopyBlock f32R.four.done f32R.second f32.ar f32.br f32.aa f32.bb := by r_copy
theorem againf32R : Again f32 f32R := by f_again 0x2225bd
theorem nextf32R : Next f32R := by f_next 0x2226bd

end Forest
end HarnessX86.Process
