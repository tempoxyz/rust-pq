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

theorem putSecret24 : Put secret24 := by app_put 0x21ddbc via store24 176
theorem putSibling24 : Put sibling24 := by app_put 0x21de4c via store24 224
theorem putChain24 : Put chain24 := by app_put 0x21d8e5 via store24 224
theorem putXmss24 : Put xmss24 := by app_put 0x21d9f9 via store24 224

end Append
end HarnessX86.Process
