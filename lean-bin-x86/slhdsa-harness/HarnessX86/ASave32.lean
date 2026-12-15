import HarnessX86.APut
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Append
open Arena
variable {m m1 m2 : Memory} {sp d origin credit ptr cap off n a len ret : Nat}
  {s t u : State} {rs : List (Nat × Nat)} {xs ys : Bytes}
variable {q : Site}

theorem putSecret32 : Put secret32 := by app_put 0x2216fc via store32 544
theorem putSibling32 : Put sibling32 := by app_put 0x221788 via store32 208
theorem putChain32 : Put chain32 := by app_put 0x22120b via store32 208
theorem putXmss32 : Put xmss32 := by app_put 0x221318 via store32 208

end Append
end HarnessX86.Process
