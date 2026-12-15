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

theorem call8 : Invoke 8 24 0x204a92 0x226b7a := by sign_invoke
theorem enter8 : Tail 0x226b7a 0x200728 0x21cab0 := by sign_tail 0x21cab0
theorem send8 : Send 0x204a92 := by sign_send 0x204ab3
theorem call9 : Invoke 9 24 0x20473c 0x226b3a := by sign_invoke
theorem enter9 : Tail 0x226b3a 0x200700 0x21cab0 := by sign_tail 0x21cab0
theorem send9 : Send 0x20473c := by sign_send 0x204747
end Signing
end HarnessX86.Process
