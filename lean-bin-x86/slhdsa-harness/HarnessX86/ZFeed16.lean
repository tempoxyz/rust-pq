import HarnessX86.ZConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

theorem key16_body : Body z16.secret := by
  stack_body 0x2190f0 or 0x21913f or 0x219ff0 at 712
theorem key16_latch : Latch z16.secret := by
  short_latch 0x2190f9 or 0x219157 count 16

theorem msg16_body (len : Nat) : Body (z16.source len) := by
  short_body 0x2193a0 or 0x2193ee or 0x219ff0 at 712

theorem msg16 (len : Nat) : Stream.Code (z16.source len) 15 z16.reset true := by
  refine ⟨by simp,by simp [Stream.live],by simp [Stream.live],by simp,by decide,msg16_body len,?_,?_,?_⟩
  · stream_latch 0x2193ac or 0x2191dc
  · stream_full 15 at 712
  · stream_reset 0x2193a0

end PrfMsg
end HarnessX86.Process
