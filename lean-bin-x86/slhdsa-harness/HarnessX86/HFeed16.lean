import HarnessX86.HConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg

theorem rnd16body : Body (h16.rnd) := by
  short_body 0x21aa70 or 0x21aab8 or 0x21accc at 216

theorem rnd16latch : Latch h16.rnd := by
  short_latch 0x21aa79 or 0x21aad0 count 16

theorem pk16body : Body (h16.pk) := by
  short_body 0x21aae0 or 0x21ab29 or 0x21accc at 216

theorem pk16latch : Latch h16.pk := by
  short_latch 0x21aae9 or 0x21ab41 count 16

theorem root16body : Body (h16.root) := by
  short_body 0x21ab50 or 0x21ab98 or 0x21accc at 216

theorem root16latch : Latch h16.root := by
  short_latch 0x21ab59 or 0x21abb0 count 16

theorem msg16body (len : Nat) : Body (h16.msg len) := by
  short_body 0x21abd0 or 0x21ac17 or 0x21accc at 216

end HMsg
end HarnessX86.Process
