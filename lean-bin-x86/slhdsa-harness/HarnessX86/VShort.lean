import HarnessX86.VParse
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

theorem frontThree (w x y z : BitVec 64) :
    (w ||| x ||| y ||| z) = z ||| (y ||| (x ||| w)) := by
  rw [BitVec.or_comm _ z,BitVec.or_comm _ y,BitVec.or_comm _ x]

end Verify
end HarnessX86.Process
