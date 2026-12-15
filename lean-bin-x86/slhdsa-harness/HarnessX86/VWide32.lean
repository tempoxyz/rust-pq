import HarnessX86.VCompare
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

theorem compare32_0 : FromByte 0x225323 0x224dc1 32 1 → FromByte 0x225314 0x224dc1 32 0 := by
  v_cmp 0 to 0x225323 0x224dc1
theorem compare32_1 : FromByte 0x225332 0x224dc1 32 2 → FromByte 0x225323 0x224dc1 32 1 := by
  v_cmp 1 to 0x225332 0x224dc1
theorem compare32_2 : FromByte 0x225341 0x224dc1 32 3 → FromByte 0x225332 0x224dc1 32 2 := by
  v_cmp 2 to 0x225341 0x224dc1
theorem compare32_3 : FromByte 0x225350 0x224dc1 32 4 → FromByte 0x225341 0x224dc1 32 3 := by
  v_cmp 3 to 0x225350 0x224dc1
theorem compare32_4 : FromByte 0x22535f 0x224dc1 32 5 → FromByte 0x225350 0x224dc1 32 4 := by
  v_cmp 4 to 0x22535f 0x224dc1
theorem compare32_5 : FromByte 0x22536e 0x224dc1 32 6 → FromByte 0x22535f 0x224dc1 32 5 := by
  v_cmp 5 to 0x22536e 0x224dc1
theorem compare32_6 : FromByte 0x22537d 0x224dc1 32 7 → FromByte 0x22536e 0x224dc1 32 6 := by
  v_cmp 6 to 0x22537d 0x224dc1
theorem compare32_7 : FromByte 0x22538c 0x224dc1 32 8 → FromByte 0x22537d 0x224dc1 32 7 := by
  v_cmp 7 to 0x22538c 0x224dc1
theorem compare32_8 : FromByte 0x22539b 0x224dc1 32 9 → FromByte 0x22538c 0x224dc1 32 8 := by
  v_cmp 8 to 0x22539b 0x224dc1
theorem compare32_9 : FromByte 0x2253aa 0x224dc1 32 10 → FromByte 0x22539b 0x224dc1 32 9 := by
  v_cmp 9 to 0x2253aa 0x224dc1
theorem compare32_10 : FromByte 0x2253b9 0x224dc1 32 11 → FromByte 0x2253aa 0x224dc1 32 10 := by
  v_cmp 10 to 0x2253b9 0x224dc1
theorem compare32_11 : FromByte 0x2253c8 0x224dc1 32 12 → FromByte 0x2253b9 0x224dc1 32 11 := by
  v_cmp 11 to 0x2253c8 0x224dc1
theorem compare32_12 : FromByte 0x2253d7 0x224dc1 32 13 → FromByte 0x2253c8 0x224dc1 32 12 := by
  v_cmp 12 to 0x2253d7 0x224dc1
theorem compare32_13 : FromByte 0x2253e6 0x224dc1 32 14 → FromByte 0x2253d7 0x224dc1 32 13 := by
  v_cmp 13 to 0x2253e6 0x224dc1
theorem compare32_14 : FromByte 0x2253f5 0x224dc1 32 15 → FromByte 0x2253e6 0x224dc1 32 14 := by
  v_cmp 14 to 0x2253f5 0x224dc1
theorem compare32_15 : FromByte 0x225404 0x224dc1 32 16 → FromByte 0x2253f5 0x224dc1 32 15 := by
  v_cmp 15 to 0x225404 0x224dc1
theorem compare32_16 : FromByte 0x225413 0x224dc1 32 17 → FromByte 0x225404 0x224dc1 32 16 := by
  v_cmp 16 to 0x225413 0x224dc1
theorem compare32_17 : FromByte 0x225422 0x224dc1 32 18 → FromByte 0x225413 0x224dc1 32 17 := by
  v_cmp 17 to 0x225422 0x224dc1
theorem compare32_18 : FromByte 0x225431 0x224dc1 32 19 → FromByte 0x225422 0x224dc1 32 18 := by
  v_cmp 18 to 0x225431 0x224dc1
theorem compare32_19 : FromByte 0x225440 0x224dc1 32 20 → FromByte 0x225431 0x224dc1 32 19 := by
  v_cmp 19 to 0x225440 0x224dc1
theorem compare32_20 : FromByte 0x22544f 0x224dc1 32 21 → FromByte 0x225440 0x224dc1 32 20 := by
  v_cmp 20 to 0x22544f 0x224dc1
theorem compare32_21 : FromByte 0x22545e 0x224dc1 32 22 → FromByte 0x22544f 0x224dc1 32 21 := by
  v_cmp 21 to 0x22545e 0x224dc1
theorem compare32_22 : FromByte 0x22546d 0x224dc1 32 23 → FromByte 0x22545e 0x224dc1 32 22 := by
  v_cmp 22 to 0x22546d 0x224dc1
theorem compare32_23 : FromByte 0x22547c 0x224dc1 32 24 → FromByte 0x22546d 0x224dc1 32 23 := by
  v_cmp 23 to 0x22547c 0x224dc1
theorem compare32_24 : FromByte 0x22548b 0x224dc1 32 25 → FromByte 0x22547c 0x224dc1 32 24 := by
  v_cmp 24 to 0x22548b 0x224dc1
theorem compare32_25 : FromByte 0x22549a 0x224dc1 32 26 → FromByte 0x22548b 0x224dc1 32 25 := by
  v_cmp 25 to 0x22549a 0x224dc1
theorem compare32_26 : FromByte 0x2254a9 0x224dc1 32 27 → FromByte 0x22549a 0x224dc1 32 26 := by
  v_cmp 26 to 0x2254a9 0x224dc1
theorem compare32_27 : FromByte 0x2254b8 0x224dc1 32 28 → FromByte 0x2254a9 0x224dc1 32 27 := by
  v_cmp 27 to 0x2254b8 0x224dc1
theorem compare32_28 : FromByte 0x2254c7 0x224dc1 32 29 → FromByte 0x2254b8 0x224dc1 32 28 := by
  v_cmp 28 to 0x2254c7 0x224dc1
theorem compare32_29 : FromByte 0x2254d6 0x224dc1 32 30 → FromByte 0x2254c7 0x224dc1 32 29 := by
  v_cmp 29 to 0x2254d6 0x224dc1
theorem compare32_30 : FromByte 0x2254e5 0x224dc1 32 31 → FromByte 0x2254d6 0x224dc1 32 30 := by
  v_cmp 30 to 0x2254e5 0x224dc1
theorem compare32_31 : FromByte 0x2254e5 0x224dc1 32 31 := by v_last

theorem compare32 : FromByte 0x225314 0x224dc1 32 0 := by
  apply compare32_0
  apply compare32_1
  apply compare32_2
  apply compare32_3
  apply compare32_4
  apply compare32_5
  apply compare32_6
  apply compare32_7
  apply compare32_8
  apply compare32_9
  apply compare32_10
  apply compare32_11
  apply compare32_12
  apply compare32_13
  apply compare32_14
  apply compare32_15
  apply compare32_16
  apply compare32_17
  apply compare32_18
  apply compare32_19
  apply compare32_20
  apply compare32_21
  apply compare32_22
  apply compare32_23
  apply compare32_24
  apply compare32_25
  apply compare32_26
  apply compare32_27
  apply compare32_28
  apply compare32_29
  apply compare32_30
  apply compare32_31

theorem test32 : Test v32 := testWide _ rfl rfl (by decide) (by decide) compare32

end Verify
end HarnessX86.Process
