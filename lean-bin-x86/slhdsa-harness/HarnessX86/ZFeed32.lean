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

theorem key32_body : Body z32.secret := by
  stack_body 0x220490 or 0x2204df or 0x220648 at 744
theorem key32_latch : Latch z32.secret := by
  short_latch 0x220499 or 0x2204f7 count 32

theorem msg32_body (len : Nat) : Body (z32.source len) := by
  short_body 0x220730 or 0x22077e or 0x220648 at 744

theorem msg32 (len : Nat) : Stream.Code (z32.source len) 15 z32.reset true := by
  refine ⟨by simp,by simp [Stream.live],by simp [Stream.live],by simp,by decide,msg32_body len,?_,?_,?_⟩
  · stream_latch 0x22073c or 0x22057c
  · stream_full 15 at 744
  · stream_reset 0x220730

end PrfMsg
end HarnessX86.Process
