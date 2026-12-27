import HarnessX86.Tables
import HarnessX86.ArenaSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


open Arena

def HasSet (m : Memory) : Prop :=
  m.accessible 0x227da8 8 false = true ∧ m.readLE 0x227da8 8 = 0x205a10

theorem AtSet.zeroFill {b : Boot} {op set : BitVec 8} {xs : Bytes} {s : State}
    (h : AtSet b op set xs s) : HasSet s.mem := by
  constructor
  · exact readAccess _ ⟨0x227da0,0x260,false⟩ _ _ (by rw [h.regs];simp [regions])
      (by decide) (by decide) (by decide)
  · let gotMem : Memory := ⟨fun a => BitVec.ofNat 8 (got[a-0x227da0]?.getD 0), []⟩
    refine (le_eq s.mem gotMem 0x227da8 8 ?_).trans (by unfold gotMem; decide +kernel)
    intro a hlo hhi
    rw [h.const _ (by omega),mappedByte,ite_eq_right (by omega)]
    change (if a < 0x200000 then _ else if a < 0x200200 then _
      else if a < 0x2034ec then _ else if a < 0x226d9d then _
      else if a < 0x227db0 then BitVec.ofNat 8 (got[a-0x227da0]?.getD 0) else _) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_left (by omega)]

theorem AtSet.initialPool {b : Boot} {op set : BitVec 8} {xs : Bytes} {s : State}
    (h : AtSet b op set xs s) : Pool s.mem 0 := by
  refine ⟨by decide,?_,?_,h.tables.copy⟩
  · let empty : Memory := ⟨fun _ => 0,[]⟩
    refine (le_eq s.mem empty cursor 8 ?_).trans (by decide +kernel)
    intro a lo hi
    have a0 : a < inputBase := by unfold cursor at lo hi;unfold inputBase;omega
    have a1 : a < bssEnd := by unfold bssEnd;omega
    have a2 : 0x227db0 ≤ a := by unfold cursor at lo;omega
    rw [h.data _ a1]
    change (if inputBase ≤ a ∧ _ then _ else mappedByte b a) = _
    rw [ite_eq_right (by omega),mappedByte,ite_eq_right (by omega)]
    change (if a < 0x200000 then _ else if a < 0x200200 then _
      else if a < 0x2034ec then _ else if a < 0x226d9d then _
      else if a < 0x227db0 then _ else if a < bssEnd then 0 else _) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left a1]
  · simp [Janus.Arm64.Memory.accessible,h.regs,regions,Arena.base,limit,bssBase]

structure Shared (m : Memory) (off : Nat) : Prop where
  pool : Pool m off
  const : Tables m
  fill : HasSet m

theorem AtSet.shared {b : Boot} {op set : BitVec 8} {xs : Bytes} {s : State}
    (h : AtSet b op set xs s) : Shared s.mem 0 := ⟨h.initialPool,h.tables,h.zeroFill⟩

variable {m m1 : Memory} {off next : Nat} {rs : List (Nat × Nat)}

theorem Shared.advance (e : Shared m off) (f : MemFrame m m1 rs) (r : m1.regions = m.regions)
    (ro : Outside 0x200000 0x27db0 rs) (p : Pool m1 next) : Shared m1 next :=
  ⟨p,e.const.frame f r ro,(f.accessible _ _ _).trans e.fill.1,
    (f.readLE _ _ (ro.of_sub (by decide) (by decide))).trans e.fill.2⟩

theorem Shared.pass (e : Shared m off) (f : MemFrame m m1 rs) (r : m1.regions = m.regions)
    (ro : Outside 0x200000 0x27db0 rs) (p : Outside cursor 8 rs) : Shared m1 off :=
  e.advance f r ro (e.pool.pass f (ro.of_sub (by decide) (by decide)) p)

end HarnessX86.Process
