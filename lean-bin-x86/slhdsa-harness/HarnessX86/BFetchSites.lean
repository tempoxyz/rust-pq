import HarnessX86.BFetch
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
theorem selectShaSign16 : Select shaSign16 := by b_select shaSign16 at 0x2064a0 0x206450
theorem selectShaSign24 : Select shaSign24 := by b_select shaSign24 at 0x20ca80 0x20ca30
theorem selectShaSign32 : Select shaSign32 := by b_select shaSign32 at 0x212ed0 0x212e80
theorem selectShaRec16 : Select shaRec16 := by b_select shaRec16 at 0x208d70 0x208d20
theorem selectShaRec24 : Select shaRec24 := by b_select shaRec24 at 0x20ecf0 0x20ecb0
theorem selectShaRec32 : Select shaRec32 := by b_select shaRec32 at 0x215390 0x215350
theorem selectSign16 : Select sign16 := by b_select sign16 at 0x2198b0 0x219860
theorem selectSign24 : Select sign24 := by b_select sign24 at 0x21d370 0x21d320
theorem selectSign32 : Select sign32 := by b_select sign32 at 0x220c80 0x220c30
theorem getShaSign16 : Get shaSign16 := by b_get shaSign16 at 0x2064a0 0x206450 0x2064df
theorem getShaSign24 : Get shaSign24 := by b_get shaSign24 at 0x20ca80 0x20ca30 0x20cab6
theorem getShaSign32 : Get shaSign32 := by b_get shaSign32 at 0x212ed0 0x212e80 0x212f11
theorem getShaRec16 : Get shaRec16 := by b_get shaRec16 at 0x208d70 0x208d20 0x208dbd
theorem getShaRec24 : Get shaRec24 := by b_get shaRec24 at 0x20ecf0 0x20ecb0 0x20ed3b
theorem getShaRec32 : Get shaRec32 := by b_get shaRec32 at 0x215390 0x215350 0x2153db
theorem getSign16 : Get sign16 := by b_get sign16 at 0x2198b0 0x219860 0x2198e9
theorem getSign24 : Get sign24 := by b_get sign24 at 0x21d370 0x21d320 0x21d3ae
theorem getSign32 : Get sign32 := by b_get sign32 at 0x220c80 0x220c30 0x220cbd

end BaseB
end HarnessX86.Process
