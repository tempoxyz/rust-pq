import HarnessX86.ACheck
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

theorem checkSecret32 : Check secret32 := by app_check secret32 at 0x2216d7
theorem resumeSecret32 : Resume secret32 := by app_resume 0x2216d7
theorem checkSibling32 : Check sibling32 := by app_check sibling32 at 0x22175f
theorem resumeSibling32 : Resume sibling32 := by app_resume 0x22175f
theorem checkChain32 : Check chain32 := by app_check chain32 at 0x2211d4
theorem resumeChain32 : Resume chain32 := by app_resume 0x2211d4
theorem checkXmss32 : Check xmss32 := by app_check xmss32 at 0x2212e8
theorem resumeXmss32 : Resume xmss32 := by app_resume 0x2212e8

end Append
end HarnessX86.Process
