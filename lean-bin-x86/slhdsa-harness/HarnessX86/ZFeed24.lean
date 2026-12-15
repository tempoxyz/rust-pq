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

theorem key24_body : Body z24.secret := by
  stack_body 0x21cb90 or 0x21cbdf or 0x21cd48 at 712
theorem key24_latch : Latch z24.secret := by
  short_latch 0x21cb99 or 0x21cbf7 count 24

theorem msg24_body (len : Nat) : Body (z24.source len) := by
  short_body 0x21ce30 or 0x21ce7e or 0x21cd48 at 712

theorem msg24 (len : Nat) : Stream.Code (z24.source len) 15 z24.reset true := by
  refine ⟨by simp,by simp [Stream.live],by simp [Stream.live],by simp,by decide,msg24_body len,?_,?_,?_⟩
  · stream_latch 0x21ce3c or 0x21cc7c
  · stream_full 15 at 712
  · stream_reset 0x21ce30

end PrfMsg
end HarnessX86.Process
