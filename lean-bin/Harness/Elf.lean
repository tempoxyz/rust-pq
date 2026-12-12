/-
The pinned harness executable (`elf-harness/`, rebuilt by `build-harness.sh`), checked against its
SHA-256 when this file is elaborated.
-/
import Arm64
import Arm64.Trusted.Surface.FileBytes

namespace Harness

set_option maxRecDepth 2000000 in
noncomputable def elfBytes : List (BitVec 8) :=
  file_bytes% "../bin/slhdsa-harness.elf" sha256 "7a63c67234cd4781e44d2bc0aebc9d7823054b21e90abf4aa2091143b019810c"

end Harness
