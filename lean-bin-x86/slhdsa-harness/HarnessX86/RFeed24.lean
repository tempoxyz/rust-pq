import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery

abbrev r24_1 : ByteLoop := ⟨0x21f4e9,0x21f4e0,0x21f550,5,12,0,144,24⟩

theorem r24_1_body : Body r24_1 := by
  short_body 0x21f4e0 or 0x21f52b or 0x21f8e5 at 344

theorem r24_1_latch : Latch r24_1 := by
  short_latch 0x21f4e9 or 0x21f550 count 24

abbrev r24_2 : ByteLoop := ⟨0x21f5b9,0x21f5b0,0x21f620,5,4,376,144,32⟩

theorem r24_2_body : Body r24_2 := by
  stack_body 0x21f5b0 or 0x21f5fe or 0x21f8e5 at 344

theorem r24_2_latch : Latch r24_2 := by
  short_latch 0x21f5b9 or 0x21f620 count 32

abbrev r24_3 : ByteLoop := ⟨0x21f649,0x21f640,0x21f6b0,5,4,80,376,24⟩

theorem r24_3_body : Body r24_3 := by
  stack_body 0x21f640 or 0x21f68b or 0x21f8e5 at 576

theorem r24_3_latch : Latch r24_3 := by
  short_latch 0x21f649 or 0x21f6b0 count 24

abbrev r24_4 : ByteLoop := ⟨0x21f7bd,0x21f7b0,0x21f3c0,15,4,144,584,24⟩

theorem r24_4_body : Body r24_4 := by
  stack_body 0x21f7b0 or 0x21f803 or 0x21f8e5 at 784

theorem r24_4_latch : Latch r24_4 := by
  short_latch 0x21f7bd or 0x21f3c0 count 24

theorem r24_4_stream : Stream.Code r24_4 5 0x21f80b false := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,r24_4_body,Stream.fixed r24_4_latch,?_,?_⟩
  · stack_full 5 at 784
  · stream_reset 0x21f7b0

end Recovery
end HarnessX86.Process
