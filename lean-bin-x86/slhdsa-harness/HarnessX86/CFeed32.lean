import HarnessX86.StackFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain

abbrev c32_1 : ByteLoop := ⟨0x220ef9,0x220ef0,0x220f60,13,4,480,208,32⟩

theorem c32_1_body : Body c32_1 := by
  stack_body 0x220ef0 or 0x220f3f or 0x220648 at 408

theorem c32_1_latch : Latch c32_1 := by
  short_latch 0x220ef9 or 0x220f60 count 32

abbrev c32_2 : ByteLoop := ⟨0x220fc9,0x220fc0,0x221030,13,4,544,208,32⟩

theorem c32_2_body : Body c32_2 := by
  stack_body 0x220fc0 or 0x22100f or 0x220648 at 408

theorem c32_2_latch : Latch c32_2 := by
  short_latch 0x220fc9 or 0x221030 count 32

abbrev c32_3 : ByteLoop := ⟨0x221069,0x221060,0x2210d0,13,4,48,544,32⟩

theorem c32_3_body : Body c32_3 := by
  stack_body 0x221060 or 0x2210ac or 0x220648 at 744

theorem c32_3_latch : Latch c32_3 := by
  short_latch 0x221069 or 0x2210d0 count 32

end SignChain
end HarnessX86.Process
