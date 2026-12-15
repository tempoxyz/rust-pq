import HarnessX86.BPost
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}
theorem shrinkShaSign16 : Shrink shaSign16 := by b_shrink shaSign16 at 0x2064bf 0x206463
theorem shrinkShaSign24 : Shrink shaSign24 := by b_shrink shaSign24 at 0x20ca9f 0x20ca44
theorem shrinkShaSign32 : Shrink shaSign32 := by b_shrink shaSign32 at 0x212ef0 0x212e95
theorem shrinkShaRec16 : Shrink shaRec16 := by b_shrink shaRec16 at 0x208d92 0x208d36
theorem shrinkShaRec24 : Shrink shaRec24 := by b_shrink shaRec24 at 0x20ed0f 0x20ecc3
theorem shrinkShaRec32 : Shrink shaRec32 := by b_shrink shaRec32 at 0x2153af 0x215363
theorem shrinkSign16 : Shrink sign16 := by b_shrink sign16 at 0x2198cd 0x219874
theorem shrinkSign24 : Shrink sign24 := by b_shrink sign24 at 0x21d38e 0x21d335
theorem shrinkSign32 : Shrink sign32 := by b_shrink sign32 at 0x220c9e 0x220c45
theorem storeShaSign16 : Store shaSign16 := by b_store shaSign16 at 0x2072f6 0x206484
theorem storeShaSign24 : Store shaSign24 := by b_store shaSign24 at 0x20d98e 0x20ca66
theorem storeShaSign32 : Store shaSign32 := by b_store shaSign32 at 0x213fcc 0x212eb2
theorem storeShaRec16 : Store shaRec16 := by b_store shaRec16 at 0x209115 0x208d53
theorem storeShaRec24 : Store shaRec24 := by b_store shaRec24 at 0x20f2f7 0x20ecdd
theorem storeShaRec32 : Store shaRec32 := by b_store shaRec32 at 0x2159e1 0x21537d
theorem storeSign16 : Store sign16 := by b_store sign16 at 0x219ffa 0x219891
theorem storeSign24 : Store sign24 := by b_store sign24 at 0x21db7f 0x21d35a
theorem storeSign32 : Store sign32 := by b_store sign32 at 0x2214b0 0x220c67

end BaseB
end HarnessX86.Process
