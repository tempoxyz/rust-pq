import HarnessX86.RConfig
import HarnessX86.WordBytes
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

theorem take16 (s : State) (sp : Nat) (pc : s.rip = 0x21c03e#64)
    (r4 : s.regs 4 = BitVec.ofNat 64 sp) (hi : sp+536 ≤ 2^47) (hw : s.mem.accessible sp 536 true) :
    ReachesRet image 0x21c0cc s fun t =>
      saved s t ∧ t.regs 4 = s.regs 4 ∧ t.mem = copyMem s.mem sp (sp+96) 16 := by
  janus64_run until [0x21c0cc]
  refine ⟨by simp [saved,setRegF],?_⟩
  rw [Nat.mod_eq_of_lt (show s.mem.readLE (sp+104) 2 < 65536 from readLE_lt _ _ _),
    ← readLE_mod s.mem (sp+104) 8 2 (by decide)]
  exact wordBytesPair s.mem sp (sp+96) (by omega)

end Recovery
end HarnessX86.Process
