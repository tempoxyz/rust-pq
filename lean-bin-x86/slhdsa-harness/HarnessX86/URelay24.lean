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

theorem relay24_1 : Relay 72 0x211359 0x21139c 1 := by hash_relay

theorem relay24_2 : Relay 72 0x21139c 0x2113dc 2 := by hash_relay

theorem relay24_3 : Relay 72 0x2113dc 0x21141c 3 := by hash_relay

theorem relay24_4 : Relay 72 0x21141c 0x21145c 4 := by hash_relay

theorem relay24_5 : Relay 72 0x21145c 0x21149c 5 := by hash_relay

theorem relay24_6 : Relay 72 0x21149c 0x2114dc 6 := by hash_relay

theorem relay24_7 : Relay 72 0x2114dc 0x21151c 7 := by hash_relay

theorem relay24_8 : Relay 72 0x21151c 0x21155c 8 := by hash_relay

theorem relay24_9 : Relay 72 0x21155c 0x21159c 9 := by hash_relay

theorem last24 : LastRoll 72 0x21159c 0x2115c3 := by last_roll 0x2115c3

end Sha.Thash
end HarnessX86.Process
