import HarnessX86.FScope
import HarnessX86.RPad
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

abbrev finishAt (f : F) := f.n+32+f.n+f.n

def Clear (pc stop n bound dst : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+bound ≤ 2^47 → s.mem.accessible sp bound true →
    ReachesRet image (BitVec.ofNat 64 stop) s fun t =>
      t.regs = s.regs ∧ MemFrame s.mem t.mem [(sp+dst,sp+dst+n)]

def Finalize (f : F) (l : Lane) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 l.pad → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs f.ar = BitVec.ofNat 64 (sp+f.aa) → 248 ≤ sp → sp+f.acc ≤ 2^47 →
    s.mem.accessible (sp-248) (248+f.acc) true →
    s.mem.readLE (sp+f.aa+200) 8 = finishAt f →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+f.aa) ∧
      saved s t ∧ t.mem = (pad s.mem (sp+f.aa) (finishAt f)).writeLE (sp-8) 8 l.perm

macro "f_clear " hd:num : tactic => `(tactic| (
  intro s sp pc h4 hal hs hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  dsimp only [f16,f24,f32] at hs hw ⊢
  janus64_run [align,hal] until [$hd]
  repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _))

theorem pad128 (m : Memory) (p : Nat) :
    let t := xorAt m p 128 0x1f
    pad m p 128 = t.writeLE (p+128) 8 (BitVec.ofNat 64 (t.readLE (p+128) 8) ^^^ 9223372036854775808#64).toNat := by
  intro t
  rw [BitVec.toNat_xor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readLE_lt _ _ _)]
  exact (xorHighByte t (p+128)).symm

theorem padLast (m : Memory) (p : Nat) :
    let v := BitVec.ofNat 64 (m.readLE (p+128) 8) ^^^ 31#64
    pad m p 128 = (m.writeLE (p+128) 8 v.toNat).writeLE (p+128) 8 (v ^^^ 9223372036854775808#64).toNat := by
  intro v
  rw [pad128,show xorAt m p 128 0x1f = m.writeLE (p+128) 8 v.toNat from rfl,readLE_writeLE_self]
  rw [Nat.mod_eq_of_lt (show v.toNat < 256^8 from v.isLt),BitVec.ofNat_toNat,BitVec.setWidth_eq]

macro "f_pad" : tactic => `(tactic| (
  intro s sp pc h4 har lo up hw hm
  simp only [finishAt,Nat.add_assoc,Nat.reduceAdd] at har up hw hm ⊢
  janus64_run until [0x21a3c0]
  refine ⟨by bv_omega,by simp [saved,setRegF],?_⟩
  first | (rw [padLast] <;> rfl) | (rw [Recovery.pad_word _ _ _ (by decide)] <;> rfl)))

theorem clrf16L : Clear f16L.second f16L.pad f16.n f16.acc f16.tmp := by
  intro s sp pc _ _ _ _;exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _⟩
theorem padf16L : Finalize f16 f16L := by f_pad
theorem clrf16R : Clear f16R.second f16R.pad f16.n f16.acc f16.tmp := by
  intro s sp pc _ _ _ _;exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _⟩
theorem padf16R : Finalize f16 f16R := by f_pad
theorem clrf24L : Clear f24L.second f24L.pad f24.n f24.acc f24.tmp := by
  f_clear 0x21ee62
theorem padf24L : Finalize f24 f24L := by f_pad
theorem clrf24R : Clear f24R.second f24R.pad f24.n f24.acc f24.tmp := by
  f_clear 0x21ef32
theorem padf24R : Finalize f24 f24R := by f_pad
theorem clrf32L : Clear f32L.second f32L.pad f32.n f32.acc f32.tmp := by
  f_clear 0x222744
theorem padf32L : Finalize f32 f32L := by f_pad
theorem clrf32R : Clear f32R.second f32R.pad f32.n f32.acc f32.tmp := by
  f_clear 0x222814
theorem padf32R : Finalize f32 f32R := by f_pad

end Forest
end HarnessX86.Process
