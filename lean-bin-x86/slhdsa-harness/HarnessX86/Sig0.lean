import HarnessX86.SigCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Signing
open Arena
variable {s t u : State} {m m1 : Memory} {p : Spec.Params} {sk rand msg ctx sig : Bytes}
  {id par ret pc wrap after sp ptr cp pm n cap off len a : Nat}

theorem call0 : Invoke 0 16 0x2045dd 0x226c7a := by sign_invoke
theorem enter0 : Tail 0x226c7a 0x2006d8 0x205c40 := by sign_tail 0x205c40
theorem send0 : Send 0x2045dd := by sign_send 0x2045e8
theorem call1 : Invoke 1 16 0x2048e0 0x226c3a := by sign_invoke
theorem enter1 : Tail 0x226c3a 0x2006b0 0x205c40 := by sign_tail 0x205c40
theorem send1 : Send 0x2048e0 := by sign_send 0x2048eb
end Signing
end HarnessX86.Process
