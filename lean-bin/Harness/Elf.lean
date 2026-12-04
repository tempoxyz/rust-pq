/-
The pinned harness executable (`elf-harness/`, rebuilt by `build-harness.sh`), checked against its
SHA-256 when this file is elaborated.
-/
import Arm64
import Arm64.Trusted.Surface.FileBytes

namespace Harness

set_option maxRecDepth 2000000 in
noncomputable def elfBytes : List (BitVec 8) :=
  file_bytes% "../bin/slhdsa-harness.elf" sha256 "3f7c44de30cf4abd1899df727ad12d50889120db0d5dfec3f67a2b8da3ba1f5b"

end Harness
