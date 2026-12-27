import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain

abbrev c24_1 : ByteLoop := ⟨0x21d5d9,0x21d5d0,0x21d640,14,4,432,224,24⟩

theorem c24_1_body : Body c24_1 := by
  stack_body 0x21d5d0 or 0x21d61f or 0x21cd48 at 424

theorem c24_1_latch : Latch c24_1 := by
  short_latch 0x21d5d9 or 0x21d640 count 24

abbrev c24_2 : ByteLoop := ⟨0x21d6a9,0x21d6a0,0x21d710,14,4,512,224,32⟩

theorem c24_2_body : Body c24_2 := by
  stack_body 0x21d6a0 or 0x21d6ef or 0x21cd48 at 424

theorem c24_2_latch : Latch c24_2 := by
  short_latch 0x21d6a9 or 0x21d710 count 32

abbrev c24_3 : ByteLoop := ⟨0x21d749,0x21d740,0x21d7b0,14,4,32,512,24⟩

theorem c24_3_body : Body c24_3 := by
  stack_body 0x21d740 or 0x21d78c or 0x21cd48 at 712

theorem c24_3_latch : Latch c24_3 := by
  short_latch 0x21d749 or 0x21d7b0 count 24

end SignChain
end HarnessX86.Process
