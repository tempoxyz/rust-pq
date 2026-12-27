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

theorem call6 : Invoke 6 16 0x2049bb 0x226afa := by sign_invoke
theorem enter6 : Tail 0x226afa 0x2006d8 0x219030 := by sign_tail 0x219030
theorem send6 : Send 0x2049bb := by sign_send 0x2049c6
theorem call7 : Invoke 7 16 0x204877 0x226aba := by sign_invoke
theorem enter7 : Tail 0x226aba 0x2006b0 0x219030 := by sign_tail 0x219030
theorem send7 : Send 0x204877 := by sign_send 0x204882
end Signing
end HarnessX86.Process
