import HarnessX86.RConfig
import HarnessX86.StreamPull
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

theorem pull24 : Stream.Pull 0x21f768 0x21f440 5 16 144 24 584 := by
  stream_pull 0x21f768 until 0x21f440 from 144 count 24
theorem pull32 : Stream.Pull 0x223008 0x222cf0 5 16 128 32 600 := by
  stream_pull 0x223008 until 0x222cf0 from 128 count 32
theorem squeeze24 : Stream.Pull 0x21f8d5 0x21f8ef 14 16 144 24 584 := by
  stream_pull 0x21f8d5 until 0x21f8ef from 144 count 24
theorem squeeze32 : Stream.Pull 0x223185 0x22319f 12 16 128 32 600 := by
  stream_pull 0x223185 until 0x22319f from 128 count 32

end Recovery
end HarnessX86.Process
