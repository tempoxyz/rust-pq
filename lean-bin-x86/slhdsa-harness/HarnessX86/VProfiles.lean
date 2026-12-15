import HarnessX86.VCore
import HarnessX86.VTree16s
import HarnessX86.VTake16s
import HarnessX86.VTree16f
import HarnessX86.VTake16f
import HarnessX86.VTree24s
import HarnessX86.VTake24s
import HarnessX86.VTree24f
import HarnessX86.VTake24f
import HarnessX86.VTree32s
import HarnessX86.VTake32s
import HarnessX86.VTree32f
import HarnessX86.VTake32f
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

theorem decode16s : Decode v16 Spec.shake_128s :=
  ⟨profile16s,branch16,cuts16,leaf16,masks16,
    parseOf cuts16 (by decide) (by decide) (by decide) treeRead16s leafRead16s⟩
theorem decode16f : Decode v16 Spec.shake_128f :=
  ⟨profile16f,branch16,cuts16,leaf16,masks16,
    parseOf cuts16 (by decide) (by decide) (by decide) treeRead16f leafRead16f⟩
theorem decode24s : Decode v24 Spec.shake_192s :=
  ⟨profile24s,branch24,cuts24,leaf24,masks24,
    parseOf cuts24 (by decide) (by decide) (by decide) treeRead24s leafRead24s⟩
theorem decode24f : Decode v24 Spec.shake_192f :=
  ⟨profile24f,branch24,cuts24,leaf24,masks24,
    parseOf cuts24 (by decide) (by decide) (by decide) treeRead24f leafRead24f⟩
theorem decode32s : Decode v32 Spec.shake_256s :=
  ⟨profile32s,branch32,cuts32,leaf32,masks32,
    parseOf cuts32 (by decide) (by decide) (by decide) treeRead32s leafRead32s⟩
theorem decode32f : Decode v32 Spec.shake_256f :=
  ⟨profile32f,branch32,cuts32,leaf32,masks32,
    parseOf cuts32 (by decide) (by decide) (by decide) treeRead32f leafRead32f⟩

end Verify
end HarnessX86.Process
