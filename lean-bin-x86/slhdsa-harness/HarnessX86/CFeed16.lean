import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain

abbrev c16_1 : ByteLoop := ⟨0x219af9,0x219af0,0x219b60,12,4,144,160,16⟩

theorem c16_1_body : Body c16_1 := by
  stack_body 0x219af0 or 0x219b3f or 0x219ff0 at 360

theorem c16_1_latch : Latch c16_1 := by
  short_latch 0x219af9 or 0x219b60 count 16

abbrev c16_2 : ByteLoop := ⟨0x219bc9,0x219bc0,0x219c30,12,4,512,160,32⟩

theorem c16_2_body : Body c16_2 := by
  stack_body 0x219bc0 or 0x219c0f or 0x219ff0 at 360

theorem c16_2_latch : Latch c16_2 := by
  short_latch 0x219bc9 or 0x219c30 count 32

abbrev c16_3 : ByteLoop := ⟨0x219c69,0x219c60,0x219cd0,12,4,720,512,16⟩

theorem c16_3_body : Body c16_3 := by
  stack_body 0x219c60 or 0x219caf or 0x219ff0 at 712

theorem c16_3_latch : Latch c16_3 := by
  short_latch 0x219c69 or 0x219cd0 count 16

end SignChain
end HarnessX86.Process
