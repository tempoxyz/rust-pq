import Harness.Main.Sign128
import Harness.Shake.Sign16Top

open Arm64.Process Harness.Shake.Sign16

namespace Harness.Main

/-- From the pinned ELF's entry to successful exit, the entire stdout stream
equals the FIPS 205 SHAKE-128s signature for the request on stdin. -/
theorem sign_correct_spec_128s : ElfCorrect Harness.elfBytes (Sign.Pre false) (Sign.Post false) :=
  Sign.correct false sign16_ok_128s

/-- The same process-level statement for SHAKE-128f. -/
theorem sign_correct_spec_128f : ElfCorrect Harness.elfBytes (Sign.Pre true) (Sign.Post true) :=
  Sign.correct true sign16_ok_128f

end Harness.Main
