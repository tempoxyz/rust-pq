import HarnessX86.OEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

variable {z : Args} {frame sz : Nat}

/-- Both stream routines restore the same six registers in the same order. -/
def Return (pc localSz : Nat) :=
  ∀ (s t : State) (z : Args) (ret : Nat),
    t.rip=BitVec.ofNat 64 pc → t.regs 4=BitVec.ofNat 64 z.sp →
    z.sp+(localSz+56)≤2^47 → ret<2^47 → t.mem.accessible (z.sp+localSz) 56 true →
    savedSlots z s t.mem localSz → t.mem.readLE (z.sp+(localSz+48)) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (z.sp+(localSz+56)) ∧ saved s u ∧ u.mem=t.mem

local macro "stream_ret" : tactic => `(tactic| (
  intro s t z ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem ret32 : Return 0x20bbf0 360 := by stream_ret
theorem ret64 : Return 0x211e0b 152 := by stream_ret

end Sha.Stream
end HarnessX86.Process
