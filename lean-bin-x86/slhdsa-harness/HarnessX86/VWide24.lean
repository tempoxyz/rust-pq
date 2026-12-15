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

theorem compare24_0 : FromByte 0x224bef 0x224700 24 1 → FromByte 0x224be0 0x224700 24 0 := by
  v_cmp 0 to 0x224bef 0x224700
theorem compare24_1 : FromByte 0x224bfe 0x224700 24 2 → FromByte 0x224bef 0x224700 24 1 := by
  v_cmp 1 to 0x224bfe 0x224700
theorem compare24_2 : FromByte 0x224c0d 0x224700 24 3 → FromByte 0x224bfe 0x224700 24 2 := by
  v_cmp 2 to 0x224c0d 0x224700
theorem compare24_3 : FromByte 0x224c1c 0x224700 24 4 → FromByte 0x224c0d 0x224700 24 3 := by
  v_cmp 3 to 0x224c1c 0x224700
theorem compare24_4 : FromByte 0x224c2b 0x224700 24 5 → FromByte 0x224c1c 0x224700 24 4 := by
  v_cmp 4 to 0x224c2b 0x224700
theorem compare24_5 : FromByte 0x224c3a 0x224700 24 6 → FromByte 0x224c2b 0x224700 24 5 := by
  v_cmp 5 to 0x224c3a 0x224700
theorem compare24_6 : FromByte 0x224c49 0x224700 24 7 → FromByte 0x224c3a 0x224700 24 6 := by
  v_cmp 6 to 0x224c49 0x224700
theorem compare24_7 : FromByte 0x224c58 0x224700 24 8 → FromByte 0x224c49 0x224700 24 7 := by
  v_cmp 7 to 0x224c58 0x224700
theorem compare24_8 : FromByte 0x224c67 0x224700 24 9 → FromByte 0x224c58 0x224700 24 8 := by
  v_cmp 8 to 0x224c67 0x224700
theorem compare24_9 : FromByte 0x224c76 0x224700 24 10 → FromByte 0x224c67 0x224700 24 9 := by
  v_cmp 9 to 0x224c76 0x224700
theorem compare24_10 : FromByte 0x224c85 0x224700 24 11 → FromByte 0x224c76 0x224700 24 10 := by
  v_cmp 10 to 0x224c85 0x224700
theorem compare24_11 : FromByte 0x224c94 0x224700 24 12 → FromByte 0x224c85 0x224700 24 11 := by
  v_cmp 11 to 0x224c94 0x224700
theorem compare24_12 : FromByte 0x224ca3 0x224700 24 13 → FromByte 0x224c94 0x224700 24 12 := by
  v_cmp 12 to 0x224ca3 0x224700
theorem compare24_13 : FromByte 0x224cb2 0x224700 24 14 → FromByte 0x224ca3 0x224700 24 13 := by
  v_cmp 13 to 0x224cb2 0x224700
theorem compare24_14 : FromByte 0x224cc1 0x224700 24 15 → FromByte 0x224cb2 0x224700 24 14 := by
  v_cmp 14 to 0x224cc1 0x224700
theorem compare24_15 : FromByte 0x224cd0 0x224700 24 16 → FromByte 0x224cc1 0x224700 24 15 := by
  v_cmp 15 to 0x224cd0 0x224700
theorem compare24_16 : FromByte 0x224cdf 0x224700 24 17 → FromByte 0x224cd0 0x224700 24 16 := by
  v_cmp 16 to 0x224cdf 0x224700
theorem compare24_17 : FromByte 0x224cee 0x224700 24 18 → FromByte 0x224cdf 0x224700 24 17 := by
  v_cmp 17 to 0x224cee 0x224700
theorem compare24_18 : FromByte 0x224cfd 0x224700 24 19 → FromByte 0x224cee 0x224700 24 18 := by
  v_cmp 18 to 0x224cfd 0x224700
theorem compare24_19 : FromByte 0x224d0c 0x224700 24 20 → FromByte 0x224cfd 0x224700 24 19 := by
  v_cmp 19 to 0x224d0c 0x224700
theorem compare24_20 : FromByte 0x224d1b 0x224700 24 21 → FromByte 0x224d0c 0x224700 24 20 := by
  v_cmp 20 to 0x224d1b 0x224700
theorem compare24_21 : FromByte 0x224d2a 0x224700 24 22 → FromByte 0x224d1b 0x224700 24 21 := by
  v_cmp 21 to 0x224d2a 0x224700
theorem compare24_22 : FromByte 0x224d39 0x224700 24 23 → FromByte 0x224d2a 0x224700 24 22 := by
  v_cmp 22 to 0x224d39 0x224700
theorem compare24_23 : FromByte 0x224d39 0x224700 24 23 := by v_last

theorem compare24 : FromByte 0x224be0 0x224700 24 0 := by
  apply compare24_0
  apply compare24_1
  apply compare24_2
  apply compare24_3
  apply compare24_4
  apply compare24_5
  apply compare24_6
  apply compare24_7
  apply compare24_8
  apply compare24_9
  apply compare24_10
  apply compare24_11
  apply compare24_12
  apply compare24_13
  apply compare24_14
  apply compare24_15
  apply compare24_16
  apply compare24_17
  apply compare24_18
  apply compare24_19
  apply compare24_20
  apply compare24_21
  apply compare24_22
  apply compare24_23

theorem test24 : Test v24 := testWide _ rfl rfl (by decide) (by decide) compare24

end Verify
end HarnessX86.Process
