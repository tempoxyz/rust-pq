/- The three inventories are defined independently, in the modules consumed by
the primary proof, the fail-closed stepper and the Sail bridge. Import the same
source files here to check their correspondence inside one Lean kernel. -/
import Harness.Sha2.Portable.Constants
import RpqBinary.Program
import Bridge.Words

namespace Harness.Sha2.Portable
open Harness.Sha2.Sched

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

private def sites (base : Nat) (ws : List (BitVec 32)) : List (Nat × Nat) :=
  ws.zipIdx.map fun (w, i) => (base + 4 * i, w.toNat)

/-- Equality of the ordered, addressed words, including repeated opcodes.
Both hand-model slices are fetched at the shared program's link addresses. -/
theorem same_words :
    RpqBinary.Program.compressEntry = 0x234638#64 ∧
    RpqBinary.Program.scheduleEntry = 0x2347b0#64 ∧
    RpqBinary.Program.compressWords.toList = compressWords ∧
    RpqBinary.Program.scheduleWords.toList = scheduleWords ∧
    Bridge.words.map (fun (pc, w, _) => (pc, w)) =
      sites 0x234638 compressWords ++ sites 0x2347b0 scheduleWords ∧
    (Bridge.words.all fun (pc, w, _) =>
      RpqBinary.Program.code (BitVec.ofNat 64 pc) == some (BitVec.ofNat 32 w)) = true := by
  decide +kernel

/-- The independent model's K bytes are the RX bytes of this harness. -/
theorem same_constants :
    RpqBinary.Program.kAddr = 0x234ab8#64 ∧
    RpqBinary.Program.kBytes = (Harness.elfBytes.drop 0x24ab8).take 256 := by
  rw [constants_eq_elf]
  decide +kernel

end Harness.Sha2.Portable
