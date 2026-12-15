import HarnessX86.HConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg

theorem rnd24body : Body (h24.rnd) := by
  short_body 0x21e020 or 0x21e068 or 0x21e27c at 216

theorem rnd24latch : Latch h24.rnd := by
  short_latch 0x21e029 or 0x21e080 count 24

theorem pk24body : Body (h24.pk) := by
  short_body 0x21e090 or 0x21e0d9 or 0x21e27c at 216

theorem pk24latch : Latch h24.pk := by
  short_latch 0x21e099 or 0x21e0f1 count 24

theorem root24body : Body (h24.root) := by
  short_body 0x21e100 or 0x21e148 or 0x21e27c at 216

theorem root24latch : Latch h24.root := by
  short_latch 0x21e109 or 0x21e160 count 24

theorem msg24body (len : Nat) : Body (h24.msg len) := by
  short_body 0x21e180 or 0x21e1c7 or 0x21e27c at 216

end HMsg
end HarnessX86.Process
