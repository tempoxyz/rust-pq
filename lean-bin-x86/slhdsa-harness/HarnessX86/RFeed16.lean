import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery

abbrev r16_1 : ByteLoop := ⟨0x21bd29,0x21bd20,0x21bd80,5,15,0,96,16⟩

theorem r16_1_body : Body r16_1 := by
  short_body 0x21bd20 or 0x21bd68 or 0x21c18b at 296

theorem r16_1_latch : Latch r16_1 := by
  short_latch 0x21bd29 or 0x21bd80 count 16

abbrev r16_2 : ByteLoop := ⟨0x21bde9,0x21bde0,0x21be50,5,4,328,96,32⟩

theorem r16_2_body : Body r16_2 := by
  stack_body 0x21bde0 or 0x21be2b or 0x21c18b at 296

theorem r16_2_latch : Latch r16_2 := by
  short_latch 0x21bde9 or 0x21be50 count 32

abbrev r16_3 : ByteLoop := ⟨0x21be79,0x21be70,0x21bee0,5,4,0,328,16⟩

theorem r16_3_body : Body r16_3 := by
  stack_body 0x21be70 or 0x21beba or 0x21c18b at 528

theorem r16_3_latch : Latch r16_3 := by
  short_latch 0x21be79 or 0x21bee0 count 16

abbrev r16_4 : ByteLoop := ⟨0x21bf7d,0x21bf70,0x21bc30,3,4,96,536,16⟩

theorem r16_4_body : Body r16_4 := by
  stack_body 0x21bf70 or 0x21bfbf or 0x21c18b at 736

theorem r16_4_latch : Latch r16_4 := by
  short_latch 0x21bf7d or 0x21bc30 count 16

theorem r16_4_stream : Stream.Code r16_4 5 0x21bfc7 false := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,r16_4_body,Stream.fixed r16_4_latch,?_,?_⟩
  · stack_full 5 at 736
  · stream_reset 0x21bf70

end Recovery
end HarnessX86.Process
