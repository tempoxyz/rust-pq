import HarnessX86.UScatter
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

theorem seven0 : Portion 0x20ace4 0x20ad49 0 7 := by take_seven 0x20ad49 fromIndex 0

theorem seven1 : Portion 0x20ad49 0x20adc0 7 7 := by take_seven 0x20adc0 fromIndex 7

theorem seven2 : Portion 0x20adc0 0x20ae37 14 7 := by take_seven 0x20ae37 fromIndex 14

theorem seven3 : Portion 0x20ae37 0x20aeae 21 7 := by take_seven 0x20aeae fromIndex 21

theorem seven4 : Portion 0x20aeae 0x20af25 28 7 := by take_seven 0x20af25 fromIndex 28

theorem read16 : Portion 0x20ace4 0x20af25 0 35 :=
  (((seven0.append seven1 (by decide)).append seven2 (by decide)).append seven3 (by decide)).append
    seven4 (by decide)

end Sha.Thash
end HarnessX86.Process
