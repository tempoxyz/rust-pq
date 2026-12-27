import HarnessX86.DRound
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

theorem rev3 {w : Nat} (x y z : BitVec w) : z ^^^ (y ^^^ x) = x ^^^ y ^^^ z := by
  rw [BitVec.xor_comm y x,BitVec.xor_comm z]

theorem addRep {w : Nat} (x y z : BitVec w) : x+(y+z) = y+(x+z) := by
  rw [← BitVec.add_assoc,BitVec.add_comm x,BitVec.add_assoc]

end Sha
end HarnessX86.Process
