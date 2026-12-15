import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery

abbrev r32_1 : ByteLoop := ⟨0x222d99,0x222d90,0x222e00,5,15,0,128,32⟩

theorem r32_1_body : Body r32_1 := by
  short_body 0x222d90 or 0x222ddb or 0x223195 at 328

theorem r32_1_latch : Latch r32_1 := by
  short_latch 0x222d99 or 0x222e00 count 32

abbrev r32_2 : ByteLoop := ⟨0x222e69,0x222e60,0x222ed0,5,4,392,128,32⟩

theorem r32_2_body : Body r32_2 := by
  stack_body 0x222e60 or 0x222eae or 0x223195 at 328

theorem r32_2_latch : Latch r32_2 := by
  short_latch 0x222e69 or 0x222ed0 count 32

abbrev r32_3 : ByteLoop := ⟨0x222ef9,0x222ef0,0x222f60,5,4,336,392,32⟩

theorem r32_3_body : Body r32_3 := by
  stack_body 0x222ef0 or 0x222f3e or 0x223195 at 592

theorem r32_3_latch : Latch r32_3 := by
  short_latch 0x222ef9 or 0x222f60 count 32

abbrev r32_4 : ByteLoop := ⟨0x22306d,0x223060,0x222c60,13,4,128,600,32⟩

theorem r32_4_body : Body r32_4 := by
  stack_body 0x223060 or 0x2230b3 or 0x223195 at 800

theorem r32_4_latch : Latch r32_4 := by
  short_latch 0x22306d or 0x222c60 count 32

theorem r32_4_stream : Stream.Code r32_4 5 0x2230bb false := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,r32_4_body,Stream.fixed r32_4_latch,?_,?_⟩
  · stack_full 5 at 800
  · stream_reset 0x223060

end Recovery
end HarnessX86.Process
