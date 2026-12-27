import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest

abbrev f16_1 : ByteLoop := ⟨0x21b31d,0x21b310,0x21b460,15,13,0,64,16⟩

theorem f16_1_body : Body f16_1 := by
  short_body 0x21b310 or 0x21b35d or 0x21ba25 at 264

theorem f16_1_latch : Latch f16_1 := by
  short_latch 0x21b31d or 0x21b460 count 16

abbrev f16_2 : ByteLoop := ⟨0x21b3fd,0x21b3f0,0x21b530,15,13,0,64,16⟩

theorem f16_2_body : Body f16_2 := by
  short_body 0x21b3f0 or 0x21b43d or 0x21ba25 at 264

theorem f16_2_latch : Latch f16_2 := by
  short_latch 0x21b3fd or 0x21b530 count 16

abbrev f16_3 : ByteLoop := ⟨0x21b4cd,0x21b4c0,0x21b600,15,4,392,64,32⟩

theorem f16_3_body : Body f16_3 := by
  stack_body 0x21b4c0 or 0x21b510 or 0x21ba25 at 264

theorem f16_3_latch : Latch f16_3 := by
  short_latch 0x21b4cd or 0x21b600 count 32

abbrev f16_4 : ByteLoop := ⟨0x21b59d,0x21b590,0x21b690,15,4,392,64,32⟩

theorem f16_4_body : Body f16_4 := by
  stack_body 0x21b590 or 0x21b5e0 or 0x21ba25 at 264

theorem f16_4_latch : Latch f16_4 := by
  short_latch 0x21b59d or 0x21b690 count 32

abbrev f16_5 : ByteLoop := ⟨0x21b62d,0x21b620,0x21b720,15,4,320,392,16⟩

theorem f16_5_body : Body f16_5 := by
  stack_body 0x21b620 or 0x21b673 or 0x21ba25 at 592

theorem f16_5_latch : Latch f16_5 := by
  short_latch 0x21b62d or 0x21b720 count 16

abbrev f16_6 : ByteLoop := ⟨0x21b6bd,0x21b6b0,0x21b7a0,15,4,368,392,16⟩

theorem f16_6_body : Body f16_6 := by
  stack_body 0x21b6b0 or 0x21b703 or 0x21ba25 at 592

theorem f16_6_latch : Latch f16_6 := by
  short_latch 0x21b6bd or 0x21b7a0 count 16

abbrev f16_7 : ByteLoop := ⟨0x21b73d,0x21b730,0x21b820,15,4,368,392,16⟩

theorem f16_7_body : Body f16_7 := by
  stack_body 0x21b730 or 0x21b783 or 0x21ba25 at 592

theorem f16_7_latch : Latch f16_7 := by
  short_latch 0x21b73d or 0x21b820 count 16

abbrev f16_8 : ByteLoop := ⟨0x21b7b9,0x21b7b0,0x21b820,15,4,320,392,16⟩

theorem f16_8_body : Body f16_8 := by
  stack_body 0x21b7b0 or 0x21b7ff or 0x21ba25 at 592

theorem f16_8_latch : Latch f16_8 := by
  short_latch 0x21b7b9 or 0x21b820 count 16

abbrev f16_9 : ByteLoop := ⟨0x21b8bd,0x21b8b0,0x21b1a0,14,4,320,600,16⟩

theorem f16_9_body : Body f16_9 := by
  stack_body 0x21b8b0 or 0x21b903 or 0x21ba25 at 800

theorem f16_9_latch : Latch f16_9 := by
  short_latch 0x21b8bd or 0x21b1a0 count 16

theorem f16_9_stream : Stream.Code f16_9 15 0x21b90b false := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,f16_9_body,Stream.fixed f16_9_latch,?_,?_⟩
  · stack_full 15 at 800
  · stream_reset 0x21b8b0

end Forest
end HarnessX86.Process
