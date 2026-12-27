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

theorem checkSecret24 : Check secret24 := by app_check secret24 at 0x21dd99
theorem resumeSecret24 : Resume secret24 := by app_resume 0x21dd99
theorem checkSibling24 : Check sibling24 := by app_check sibling24 at 0x21de1f
theorem resumeSibling24 : Resume sibling24 := by app_resume 0x21de1f
theorem checkChain24 : Check chain24 := by app_check chain24 at 0x21d8b1
theorem resumeChain24 : Resume chain24 := by app_resume 0x21d8b1
theorem checkXmss24 : Check xmss24 := by app_check xmss24 at 0x21d9ca
theorem resumeXmss24 : Resume xmss24 := by app_resume 0x21d9ca

end Append
end HarnessX86.Process
