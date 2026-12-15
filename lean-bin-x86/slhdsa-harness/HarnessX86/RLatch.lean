import HarnessX86.RIncrease
import HarnessX86.RLoadParent
import HarnessX86.RProof
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

theorem latch {pc : Nat} (mv : LoadParent r pc) (inc : Inc r pc) : Latch r := by
  intro s z i j h s4 p hi hh jb top al hs hw
  refine chain (mv s z.sp h s4 al hs hw) ?_
  rintro t tp ⟨st,t4,mt⟩
  refine (inc t z i j tp t4 (p.pass st) hi hh jb top).mono ?_
  rintro u ⟨wu,mu⟩
  exact ⟨wu,mu.trans mt⟩

theorem code16 : Code v16 :=
  ⟨leaf16,⟨layout16,geom16,ascend16,child16,latch loadParent16 inc16⟩,publish16,ret16⟩
theorem code24 : Code v24 :=
  ⟨leaf24,⟨layout24,geom24,ascend24,child24,latch loadParent24 inc24⟩,publish24,ret24⟩
theorem code32 : Code v32 :=
  ⟨leaf32,⟨layout32,geom32,ascend32,child32,latch loadParent32 inc32⟩,publish32,ret32⟩

end Recovery
end HarnessX86.Process
