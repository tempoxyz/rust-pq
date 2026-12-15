import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest

abbrev f24_1 : ByteLoop := ⟨0x21e93d,0x21e930,0x21ea80,15,13,0,144,24⟩

theorem f24_1_body : Body f24_1 := by
  short_body 0x21e930 or 0x21e980 or 0x21f148 at 344

theorem f24_1_latch : Latch f24_1 := by
  short_latch 0x21e93d or 0x21ea80 count 24

abbrev f24_2 : ByteLoop := ⟨0x21ea1d,0x21ea10,0x21eb50,15,13,0,144,24⟩

theorem f24_2_body : Body f24_2 := by
  short_body 0x21ea10 or 0x21ea60 or 0x21f148 at 344

theorem f24_2_latch : Latch f24_2 := by
  short_latch 0x21ea1d or 0x21eb50 count 24

abbrev f24_3 : ByteLoop := ⟨0x21eaed,0x21eae0,0x21ec20,15,4,416,144,32⟩

theorem f24_3_body : Body f24_3 := by
  stack_body 0x21eae0 or 0x21eb33 or 0x21f148 at 344

theorem f24_3_latch : Latch f24_3 := by
  short_latch 0x21eaed or 0x21ec20 count 32

abbrev f24_4 : ByteLoop := ⟨0x21ebbd,0x21ebb0,0x21ecb0,15,4,416,144,32⟩

theorem f24_4_body : Body f24_4 := by
  stack_body 0x21ebb0 or 0x21ec03 or 0x21f148 at 344

theorem f24_4_latch : Latch f24_4 := by
  short_latch 0x21ebbd or 0x21ecb0 count 32

abbrev f24_5 : ByteLoop := ⟨0x21ec4d,0x21ec40,0x21ed40,15,4,352,416,24⟩

theorem f24_5_body : Body f24_5 := by
  stack_body 0x21ec40 or 0x21ec93 or 0x21f148 at 616

theorem f24_5_latch : Latch f24_5 := by
  short_latch 0x21ec4d or 0x21ed40 count 24

abbrev f24_6 : ByteLoop := ⟨0x21ecdd,0x21ecd0,0x21edc0,15,4,624,416,24⟩

theorem f24_6_body : Body f24_6 := by
  stack_body 0x21ecd0 or 0x21ed23 or 0x21f148 at 616

theorem f24_6_latch : Latch f24_6 := by
  short_latch 0x21ecdd or 0x21edc0 count 24

abbrev f24_7 : ByteLoop := ⟨0x21ed5d,0x21ed50,0x21ee40,15,4,624,416,24⟩

theorem f24_7_body : Body f24_7 := by
  stack_body 0x21ed50 or 0x21eda3 or 0x21f148 at 616

theorem f24_7_latch : Latch f24_7 := by
  short_latch 0x21ed5d or 0x21ee40 count 24

abbrev f24_8 : ByteLoop := ⟨0x21eddd,0x21edd0,0x21ef10,15,4,352,416,24⟩

theorem f24_8_body : Body f24_8 := by
  stack_body 0x21edd0 or 0x21ee23 or 0x21f148 at 616

theorem f24_8_latch : Latch f24_8 := by
  short_latch 0x21eddd or 0x21ef10 count 24

abbrev f24_9 : ByteLoop := ⟨0x21f00d,0x21f000,0x21e740,14,4,352,648,24⟩

theorem f24_9_body : Body f24_9 := by
  stack_body 0x21f000 or 0x21f053 or 0x21f148 at 848

theorem f24_9_latch : Latch f24_9 := by
  short_latch 0x21f00d or 0x21e740 count 24

theorem f24_9_stream : Stream.Code f24_9 15 0x21f05b false := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,f24_9_body,Stream.fixed f24_9_latch,?_,?_⟩
  · stack_full 15 at 848
  · stream_reset 0x21f000

end Forest
end HarnessX86.Process
