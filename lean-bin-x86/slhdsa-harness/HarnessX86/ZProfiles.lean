import HarnessX86.ZParse
import HarnessX86.ZTree16s
import HarnessX86.ZLeaf16s
import HarnessX86.ZTree16f
import HarnessX86.ZLeaf16f
import HarnessX86.ZTree24s
import HarnessX86.ZLeaf24s
import HarnessX86.ZTree24f
import HarnessX86.ZLeaf24f
import HarnessX86.ZTree32s
import HarnessX86.ZLeaf32s
import HarnessX86.ZTree32f
import HarnessX86.ZLeaf32f
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

theorem parser16s : Parser z16 Spec.shake_128s :=
  ⟨Verify.profile16s,cut16,reserved16,mask16,treeRead16s,leafRead16s,by decide⟩
theorem parser16f : Parser z16 Spec.shake_128f :=
  ⟨Verify.profile16f,cut16,reserved16,mask16,treeRead16f,leafRead16f,by decide⟩
theorem parser24s : Parser z24 Spec.shake_192s :=
  ⟨Verify.profile24s,cut24,reserved24,mask24,treeRead24s,leafRead24s,by decide⟩
theorem parser24f : Parser z24 Spec.shake_192f :=
  ⟨Verify.profile24f,cut24,reserved24,mask24,treeRead24f,leafRead24f,by decide⟩
theorem parser32s : Parser z32 Spec.shake_256s :=
  ⟨Verify.profile32s,cut32,reserved32,mask32,treeRead32s,leafRead32s,by decide⟩
theorem parser32f : Parser z32 Spec.shake_256f :=
  ⟨Verify.profile32f,cut32,reserved32,mask32,treeRead32f,leafRead32f,by decide⟩
end PrfMsg
end HarnessX86.Process
