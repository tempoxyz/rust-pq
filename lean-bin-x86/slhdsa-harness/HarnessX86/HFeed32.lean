import HarnessX86.HConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg

theorem rnd32body : Body (h32.rnd) := by
  short_body 0x221950 or 0x221998 or 0x221bac at 216

theorem rnd32latch : Latch h32.rnd := by
  short_latch 0x221959 or 0x2219b0 count 32

theorem pk32body : Body (h32.pk) := by
  short_body 0x2219c0 or 0x221a09 or 0x221bac at 216

theorem pk32latch : Latch h32.pk := by
  short_latch 0x2219c9 or 0x221a21 count 32

theorem root32body : Body (h32.root) := by
  short_body 0x221a30 or 0x221a78 or 0x221bac at 216

theorem root32latch : Latch h32.root := by
  short_latch 0x221a39 or 0x221a90 count 32

theorem msg32body (len : Nat) : Body (h32.msg len) := by
  short_body 0x221ab0 or 0x221af7 or 0x221bac at 216

end HMsg
end HarnessX86.Process
