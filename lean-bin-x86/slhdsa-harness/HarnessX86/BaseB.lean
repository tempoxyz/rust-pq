import HarnessX86.BLoop
import HarnessX86.BPostSites
import HarnessX86.BFetchSites
import HarnessX86.BGrowSites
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

theorem codeShaSign16 : Code shaSign16 :=
  ⟨layoutShaSign16,selectShaSign16,getShaSign16,shrinkShaSign16,growShaSign16,resumeShaSign16,storeShaSign16⟩
theorem codeShaSign24 : Code shaSign24 :=
  ⟨layoutShaSign24,selectShaSign24,getShaSign24,shrinkShaSign24,growShaSign24,resumeShaSign24,storeShaSign24⟩
theorem codeShaSign32 : Code shaSign32 :=
  ⟨layoutShaSign32,selectShaSign32,getShaSign32,shrinkShaSign32,growShaSign32,resumeShaSign32,storeShaSign32⟩
theorem codeShaRec16 : Code shaRec16 :=
  ⟨layoutShaRec16,selectShaRec16,getShaRec16,shrinkShaRec16,growShaRec16,resumeShaRec16,storeShaRec16⟩
theorem codeShaRec24 : Code shaRec24 :=
  ⟨layoutShaRec24,selectShaRec24,getShaRec24,shrinkShaRec24,growShaRec24,resumeShaRec24,storeShaRec24⟩
theorem codeShaRec32 : Code shaRec32 :=
  ⟨layoutShaRec32,selectShaRec32,getShaRec32,shrinkShaRec32,growShaRec32,resumeShaRec32,storeShaRec32⟩
theorem codeSign16 : Code sign16 :=
  ⟨layoutSign16,selectSign16,getSign16,shrinkSign16,growSign16,resumeSign16,storeSign16⟩
theorem codeSign24 : Code sign24 :=
  ⟨layoutSign24,selectSign24,getSign24,shrinkSign24,growSign24,resumeSign24,storeSign24⟩
theorem codeSign32 : Code sign32 :=
  ⟨layoutSign32,selectSign32,getSign32,shrinkSign32,growSign32,resumeSign32,storeSign32⟩
theorem codeRec16 : Code rec16 :=
  ⟨layoutRec16,selectRec16,getRec16,shrinkRec16,growRec16,resumeRec16,storeRec16⟩
theorem codeRec24 : Code rec24 :=
  ⟨layoutRec24,selectRec24,getRec24,shrinkRec24,growRec24,resumeRec24,storeRec24⟩
theorem codeRec32 : Code rec32 :=
  ⟨layoutRec32,selectRec32,getRec32,shrinkRec32,growRec32,resumeRec32,storeRec32⟩

end BaseB
end HarnessX86.Process
