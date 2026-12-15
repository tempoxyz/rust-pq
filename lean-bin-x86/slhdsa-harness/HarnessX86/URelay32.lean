import HarnessX86.URelay
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}
open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run)
variable {v : List Word} {o target : Nat}

theorem relay32_1 : Relay 64 0x217b7f 0x217bc2 1 := by hash_relay

theorem relay32_2 : Relay 64 0x217bc2 0x217c02 2 := by hash_relay

theorem relay32_3 : Relay 64 0x217c02 0x217c42 3 := by hash_relay

theorem relay32_4 : Relay 64 0x217c42 0x217c82 4 := by hash_relay

theorem relay32_5 : Relay 64 0x217c82 0x217cc2 5 := by hash_relay

theorem relay32_6 : Relay 64 0x217cc2 0x217d02 6 := by hash_relay

theorem relay32_7 : Relay 64 0x217d02 0x217d42 7 := by hash_relay

theorem relay32_8 : Relay 64 0x217d42 0x217d82 8 := by hash_relay

theorem relay32_9 : Relay 64 0x217d82 0x217dc2 9 := by hash_relay

theorem relay32_10 : Relay 64 0x217dc2 0x217e02 10 := by hash_relay

theorem relay32_11 : Relay 64 0x217e02 0x217e42 11 := by hash_relay

theorem relay32_12 : Relay 64 0x217e42 0x217e82 12 := by hash_relay

theorem relay32_13 : Relay 64 0x217e82 0x217ec2 13 := by hash_relay

theorem relay32_14 : Relay 64 0x217ec2 0x217f02 14 := by hash_relay

theorem relay32_15 : Relay 64 0x217f02 0x217f42 15 := by hash_relay

theorem relay32_16 : Relay 64 0x217f42 0x217f82 16 := by hash_relay

theorem relay32_17 : Relay 64 0x217f82 0x217fc2 17 := by hash_relay

theorem last32 : LastRoll 64 0x217fc2 0x217fe9 := by last_roll 0x217fe9

end Sha.Thash
end HarnessX86.Process
