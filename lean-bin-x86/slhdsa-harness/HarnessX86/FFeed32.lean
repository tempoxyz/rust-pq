import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest

abbrev f32_1 : ByteLoop := ⟨0x22221d,0x222210,0x222360,15,13,0,112,32⟩

theorem f32_1_body : Body f32_1 := by
  short_body 0x222210 or 0x22225d or 0x222a15 at 312

theorem f32_1_latch : Latch f32_1 := by
  short_latch 0x22221d or 0x222360 count 32

abbrev f32_2 : ByteLoop := ⟨0x2222fd,0x2222f0,0x222430,15,13,0,112,32⟩

theorem f32_2_body : Body f32_2 := by
  short_body 0x2222f0 or 0x22233d or 0x222a15 at 312

theorem f32_2_latch : Latch f32_2 := by
  short_latch 0x2222fd or 0x222430 count 32

abbrev f32_3 : ByteLoop := ⟨0x2223cd,0x2223c0,0x222500,15,4,416,112,32⟩

theorem f32_3_body : Body f32_3 := by
  stack_body 0x2223c0 or 0x222410 or 0x222a15 at 312

theorem f32_3_latch : Latch f32_3 := by
  short_latch 0x2223cd or 0x222500 count 32

abbrev f32_4 : ByteLoop := ⟨0x22249d,0x222490,0x222590,15,4,416,112,32⟩

theorem f32_4_body : Body f32_4 := by
  stack_body 0x222490 or 0x2224e0 or 0x222a15 at 312

theorem f32_4_latch : Latch f32_4 := by
  short_latch 0x22249d or 0x222590 count 32

abbrev f32_5 : ByteLoop := ⟨0x22252d,0x222520,0x222620,15,4,352,416,32⟩

theorem f32_5_body : Body f32_5 := by
  stack_body 0x222520 or 0x222573 or 0x222a15 at 616

theorem f32_5_latch : Latch f32_5 := by
  short_latch 0x22252d or 0x222620 count 32

abbrev f32_6 : ByteLoop := ⟨0x2225bd,0x2225b0,0x2226a0,15,4,624,416,32⟩

theorem f32_6_body : Body f32_6 := by
  stack_body 0x2225b0 or 0x222603 or 0x222a15 at 616

theorem f32_6_latch : Latch f32_6 := by
  short_latch 0x2225bd or 0x2226a0 count 32

abbrev f32_7 : ByteLoop := ⟨0x22263d,0x222630,0x222720,15,4,624,416,32⟩

theorem f32_7_body : Body f32_7 := by
  stack_body 0x222630 or 0x222683 or 0x222a15 at 616

theorem f32_7_latch : Latch f32_7 := by
  short_latch 0x22263d or 0x222720 count 32

abbrev f32_8 : ByteLoop := ⟨0x2226bd,0x2226b0,0x2227f0,15,4,352,416,32⟩

theorem f32_8_body : Body f32_8 := by
  stack_body 0x2226b0 or 0x222703 or 0x222a15 at 616

theorem f32_8_latch : Latch f32_8 := by
  short_latch 0x2226bd or 0x2227f0 count 32

abbrev f32_9 : ByteLoop := ⟨0x2228ed,0x2228e0,0x222050,14,4,352,664,32⟩

theorem f32_9_body : Body f32_9 := by
  stack_body 0x2228e0 or 0x222933 or 0x222a15 at 864

theorem f32_9_latch : Latch f32_9 := by
  short_latch 0x2228ed or 0x222050 count 32

theorem f32_9_stream : Stream.Code f32_9 15 0x22293b false := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,f32_9_body,Stream.fixed f32_9_latch,?_,?_⟩
  · stack_full 15 at 864
  · stream_reset 0x2228e0

end Forest
end HarnessX86.Process
