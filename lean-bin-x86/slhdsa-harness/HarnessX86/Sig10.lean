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

theorem call10 : Invoke 10 32 0x204a2d 0x226bfa := by sign_invoke
theorem enter10 : Tail 0x226bfa 0x200778 0x2203b0 := by sign_tail 0x2203b0
theorem send10 : Send 0x204a2d := by sign_send 0x204a38
theorem call11 : Invoke 11 32 0x204661 0x226bba := by sign_invoke
theorem enter11 : Tail 0x226bba 0x200750 0x2203b0 := by sign_tail 0x2203b0
theorem send11 : Send 0x204661 := by sign_send 0x20466c
end Signing
end HarnessX86.Process
