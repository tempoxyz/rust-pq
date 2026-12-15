import HarnessX86.QZero
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}

private theorem clear16_0 : Clears 0x209a82 0x209b2d := by part_clear 0x209b2d count 24

private theorem clear16_1 : Clears 0x209b2d 0x209bed := by part_clear 0x209bed count 24

private theorem clear16_2 : Clears 0x209bed 0x209cad := by part_clear 0x209cad count 24

private theorem clear16_3 : Clears 0x209cad 0x209d6d := by part_clear 0x209d6d count 24

private theorem clear16_4 : Clears 0x209d6d 0x209e2d := by part_clear 0x209e2d count 24

private theorem clear16_5 : Clears 0x209e2d 0x209eed := by part_clear 0x209eed count 24

private theorem clear16_6 : Clears 0x209eed 0x209fad := by part_clear 0x209fad count 24

private theorem clear16_7 : Clears 0x209fad 0x20a06d := by part_clear 0x20a06d count 24

private theorem clear16_8 : Clears 0x20a06d 0x20a12d := by part_clear 0x20a12d count 24

private theorem clear16_9 : Clears 0x20a12d 0x20a1ed := by part_clear 0x20a1ed count 24

private theorem clear16_10 : Clears 0x20a1ed 0x20a2ad := by part_clear 0x20a2ad count 24

private theorem clear16_11 : Clears 0x20a2ad 0x20a2c5 := by part_clear 0x20a2c5 count 3

theorem clear16 : Clears 0x209a82 0x20a2c5 :=
  (((((((((((clear16_0.trans clear16_1).trans clear16_2).trans clear16_3).trans clear16_4).trans clear16_5).trans clear16_6).trans clear16_7).trans clear16_8).trans clear16_9).trans clear16_10).trans clear16_11)

end Sha.Keys
end HarnessX86.Process
