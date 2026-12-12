/- The K table is in an RX file-backed page following .text, not a
hypothesis about an unrelated address or a writable copy of the table. -/
import Harness.Sha2.Portable.Round
import Harness.Main.Init
import ProofLib.Hoare.SubroutineHook

open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection Harness.Sha2.Sched

namespace Harness.Sha2.Portable

set_option maxRecDepth 4000000 in
theorem constants_eq_elf :
    (Harness.elfBytes.drop 0x24ab8).take 256 = enc32 Spec.SHA256.K := by
  rfl_kernel

theorem table_bytes (ws : List (BitVec 32)) (a : BitVec 64) :
    pointsToArray 4 (· ↦₃₂ᵣ ·) a ws = (a ↦ᵣ enc32 ws) := by
  induction ws generalizing a with
  | nil => simp only [pointsToArray_nil, enc32, List.flatMap_nil, pointsToBytesRO_nil]
  | cons w ws ih =>
    rw [pointsToArray_cons, ih, pointsTo32RO_eq_pointsToBytesRO,
      show enc32 (w :: ws) = unpack32 w ++ enc32 ws from rfl, pointsToBytesRO_append]
    rfl

theorem rx_intro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hb : Obj.HoldsBytes m a bs (fun _ => .rx)) (hl : bs.length ≤ 2 ^ 64)
    {P : SepProp} (hp : m ⊨ P) : m ⊨ (a ↦ᵣ bs) ∗ P := by
  refine (IsBlockRO.pointsToBytesRO a bs hl).intro_of_rx ?_ ?_ hp
  · intro x hx
    have h := (hb (x - a).toNat hx).2
    have heq : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rwa [heq] at h
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < bs.length
    · rw [ObjectLoad.readBytes_getElem? _ _ _ _ hi, List.getElem?_eq_getElem hi]
      exact congrArg some (hb i hi).1
    · have h : ¬ i < (m.readBytes a bs.length).length := by rw [Memory.readBytes_length]; exact hi
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- Any successfully loaded harness supplies the table precondition, with
the same value and address used by the ADRP/ADD and LDR instructions. -/
theorem constants_loaded {inputs : ProcessInputs} {s : State}
    (hload : Harness.Main.harnessElf.loadState inputs = .ok s)
    {P : SepProp} (hp : s.mem ⊨ P) : s.mem ⊨ portableK ∗ P := by
  have hl : (enc32 Spec.SHA256.K).length = 256 := by
    rw [enc32_length, Harness.Sha2.SF256.K_length]
  rw [portableK, table_bytes]
  exact rx_intro (Harness.Main.holds_rx hload 0x22ab8 (enc32 Spec.SHA256.K)
    (by rw [hl]; decide) (by rw [hl]; exact constants_eq_elf)) (by rw [hl]; decide) hp

end Harness.Sha2.Portable
