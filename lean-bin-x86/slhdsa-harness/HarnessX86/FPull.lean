import HarnessX86.FScope
import HarnessX86.StreamPull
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

def Extract (pc stop idx dst off n bound : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    sp+bound ≤ 2^47 → s.mem.accessible sp bound true →
    ReachesRet image (BitVec.ofNat 64 stop) s fun t =>
      Stream.Keep idx s t ∧ MemFrame s.mem t.mem [(sp+dst,sp+dst+n)] ∧
      outBytes t.mem (sp+dst) n = outBytes s.mem (sp+off) n

theorem imm (pc idx dst n bound : Nat) : Extract pc pc idx dst dst n bound := by
  intro s sp hp _ _ _
  exact ReachesRet.done hp ⟨fun _ _ _ => rfl,MemFrame.refl _ _,rfl⟩

def Init (pc start idx : Nat) : Prop := ∀ (s : State), s.rip = BitVec.ofNat 64 pc →
    ReachesRet image (BitVec.ofNat 64 start) s fun t =>
      Stream.Keep idx s t ∧ t.regs 0 = 0 ∧ t.regs idx = 0 ∧ t.mem = s.mem

theorem extract {pc start stop idx dst off n bound : Nat}
    (p : Stream.Pull start stop idx dst off n bound) (c : Init pc start idx)
    (h : 4 ≠ idx) (hn : 0 < n) (sep : dst+n ≤ off ∨ off+n ≤ dst) :
    Extract pc stop idx dst off n bound := by
  intro s sp hp h4 hi hw
  refine chain (c _ hp) ?_
  rintro t tp ⟨kt,t0,ti,mt⟩
  refine (p.loop h sep sp hi n t 0 (by omega) (by rw [ite_eq_right (by omega : 0≠n)];exact tp)
    ((kt 4 (by decide) h).trans h4) t0 ti (by rw [mt];exact hw)).mono ?_
  rintro u ⟨ku,mu⟩
  rw [mu,mt,Nat.add_zero,Nat.add_zero,copy_out]
  exact ⟨kt.trans ku,copy_frame ..,rfl⟩

macro "f_ex " src:num " at " head:num " until " stop:num " length " n:num : tactic => `(tactic| (
  refine extract (start:=$head) ?_ ?_ (by decide) (by decide) (by omega)
  · stream_pull $head until $stop from $src count $n
  · intro s pc
    janus64_run until [$head]
    intro w hw ne
    simp [Stream.live] at hw
    simp [setRegF,ne,show w ≠ 0 by omega]))

theorem getf16L : Extract 0x21b877 0x21b877 15 64 64 16 600 := by
  apply imm
theorem getf16R : Extract 0x21b877 0x21b877 15 64 64 16 600 := by
  apply imm
theorem getf24L : Extract 0x21eeab 0x21e830 15 64 144 24 648 := by
  f_ex 144 at 0x21eef9 until 0x21e830 length 24
theorem getf24R : Extract 0x21ef7b 0x21e830 15 64 144 24 648 := by
  f_ex 144 at 0x21efc9 until 0x21e830 length 24
theorem getf32L : Extract 0x22278a 0x222110 15 320 112 32 664 := by
  f_ex 112 at 0x2227d9 until 0x222110 length 32
theorem getf32R : Extract 0x22285a 0x222110 15 320 112 32 664 := by
  f_ex 112 at 0x2228a9 until 0x222110 length 32

theorem finalGet16 : Extract 0x21b97b 0x21b97b 14 64 64 16 600 := by
  apply imm
theorem finalGet24 : Extract 0x21f0ee 0x21f152 14 416 144 24 648 := by
  f_ex 144 at 0x21f138 until 0x21f152 length 24
theorem finalGet32 : Extract 0x2229c1 0x222a1f 14 416 112 32 664 := by
  f_ex 112 at 0x222a05 until 0x222a1f length 32

end Forest
end HarnessX86.Process
