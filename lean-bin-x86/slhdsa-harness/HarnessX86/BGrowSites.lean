import HarnessX86.BGrow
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
theorem growShaSign16 : Grow shaSign16 := by b_grow shaSign16
theorem growShaSign24 : Grow shaSign24 := by b_grow shaSign24
theorem growShaSign32 : Grow shaSign32 := by b_grow shaSign32
theorem growShaRec16 : Grow shaRec16 := by b_grow shaRec16
theorem growShaRec24 : Grow shaRec24 := by b_grow shaRec24
theorem growShaRec32 : Grow shaRec32 := by b_grow shaRec32
theorem growSign16 : Grow sign16 := by b_grow sign16
theorem growSign24 : Grow sign24 := by b_grow sign24
theorem growSign32 : Grow sign32 := by b_grow sign32
theorem resumeShaSign16 : Resume shaSign16 := by b_resume shaSign16 to 0x206463
theorem resumeShaSign24 : Resume shaSign24 := by b_resume shaSign24 to 0x20ca44
theorem resumeShaSign32 : Resume shaSign32 := by b_resume shaSign32 to 0x212e95
theorem resumeShaRec16 : Resume shaRec16 := by b_resume shaRec16 to 0x208d36
theorem resumeShaRec24 : Resume shaRec24 := by b_resume shaRec24 to 0x20ecc3
theorem resumeShaRec32 : Resume shaRec32 := by b_resume shaRec32 to 0x215363
theorem resumeSign16 : Resume sign16 := by b_resume sign16 to 0x219874
theorem resumeSign24 : Resume sign24 := by b_resume sign24 to 0x21d335
theorem resumeSign32 : Resume sign32 := by b_resume sign32 to 0x220c45

end BaseB
end HarnessX86.Process
