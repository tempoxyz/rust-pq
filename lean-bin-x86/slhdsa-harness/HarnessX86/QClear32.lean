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

private theorem clear32_0 : Clears 0x216502 0x2165ad := by part_clear 0x2165ad count 24

private theorem clear32_1 : Clears 0x2165ad 0x21666d := by part_clear 0x21666d count 24

private theorem clear32_2 : Clears 0x21666d 0x21672d := by part_clear 0x21672d count 24

private theorem clear32_3 : Clears 0x21672d 0x2167ed := by part_clear 0x2167ed count 24

private theorem clear32_4 : Clears 0x2167ed 0x2168ad := by part_clear 0x2168ad count 24

private theorem clear32_5 : Clears 0x2168ad 0x21696d := by part_clear 0x21696d count 24

private theorem clear32_6 : Clears 0x21696d 0x216a2d := by part_clear 0x216a2d count 24

private theorem clear32_7 : Clears 0x216a2d 0x216aed := by part_clear 0x216aed count 24

private theorem clear32_8 : Clears 0x216aed 0x216bad := by part_clear 0x216bad count 24

private theorem clear32_9 : Clears 0x216bad 0x216c6d := by part_clear 0x216c6d count 24

private theorem clear32_10 : Clears 0x216c6d 0x216d2d := by part_clear 0x216d2d count 24

private theorem clear32_11 : Clears 0x216d2d 0x216d45 := by part_clear 0x216d45 count 3

theorem clear32 : Clears 0x216502 0x216d45 :=
  (((((((((((clear32_0.trans clear32_1).trans clear32_2).trans clear32_3).trans clear32_4).trans clear32_5).trans clear32_6).trans clear32_7).trans clear32_8).trans clear32_9).trans clear32_10).trans clear32_11)

end Sha.Keys
end HarnessX86.Process
