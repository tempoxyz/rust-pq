/-
The pinned harness executable (`harness/`, rebuilt by `build-harness.sh`), checked against its
SHA-256 when this file is elaborated.
-/
import Arm64
import Arm64.Trusted.Surface.FileBytes

namespace Harness

set_option maxRecDepth 2000000 in
noncomputable def elfBytes : List (BitVec 8) :=
  file_bytes% "../bin/slhdsa-harness.elf" sha256 "c8a0f98c9ab1eca69005ade23cd43936461e4e792bc72236d9961fbe02198b62"

end Harness
