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

theorem call2 : Invoke 2 24 0x2047a5 0x226cfa := by sign_invoke
theorem enter2 : Tail 0x226cfa 0x200728 0x20c4c0 := by sign_tail 0x20c4c0
theorem send2 : Send 0x2047a5 := by sign_send 0x2047b0
theorem call3 : Invoke 3 24 0x20480e 0x226cba := by sign_invoke
theorem enter3 : Tail 0x226cba 0x200700 0x20c4c0 := by sign_tail 0x20c4c0
theorem send3 : Send 0x20480e := by sign_send 0x204819
end Signing
end HarnessX86.Process
