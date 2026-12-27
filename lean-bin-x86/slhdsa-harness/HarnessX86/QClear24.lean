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

private theorem clear24_0 : Clears 0x20fe22 0x20fecd := by part_clear 0x20fecd count 24

private theorem clear24_1 : Clears 0x20fecd 0x20ff8d := by part_clear 0x20ff8d count 24

private theorem clear24_2 : Clears 0x20ff8d 0x21004d := by part_clear 0x21004d count 24

private theorem clear24_3 : Clears 0x21004d 0x21010d := by part_clear 0x21010d count 24

private theorem clear24_4 : Clears 0x21010d 0x2101cd := by part_clear 0x2101cd count 24

private theorem clear24_5 : Clears 0x2101cd 0x21028d := by part_clear 0x21028d count 24

private theorem clear24_6 : Clears 0x21028d 0x21034d := by part_clear 0x21034d count 24

private theorem clear24_7 : Clears 0x21034d 0x21040d := by part_clear 0x21040d count 24

private theorem clear24_8 : Clears 0x21040d 0x2104cd := by part_clear 0x2104cd count 24

private theorem clear24_9 : Clears 0x2104cd 0x21058d := by part_clear 0x21058d count 24

private theorem clear24_10 : Clears 0x21058d 0x21064d := by part_clear 0x21064d count 24

private theorem clear24_11 : Clears 0x21064d 0x210665 := by part_clear 0x210665 count 3

theorem clear24 : Clears 0x20fe22 0x210665 :=
  (((((((((((clear24_0.trans clear24_1).trans clear24_2).trans clear24_3).trans clear24_4).trans clear24_5).trans clear24_6).trans clear24_7).trans clear24_8).trans clear24_9).trans clear24_10).trans clear24_11)

end Sha.Keys
end HarnessX86.Process
