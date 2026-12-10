/-
The pinned harness executable (`elf-harness/`, rebuilt by `build-harness.sh`), checked against its
SHA-256 when this file is elaborated.
-/
import Arm64
import Arm64.Trusted.Surface.FileBytes

namespace Harness

set_option maxRecDepth 2000000 in
noncomputable def elfBytes : List (BitVec 8) :=
  file_bytes% "../bin/slhdsa-harness.elf" sha256 "70a6f9e5268d1894321fe38dea1de734311c82de4ca63a92e731e42770cc2665"

end Harness
