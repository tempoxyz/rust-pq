import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Counter
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem startStream (s : State) (vec seedp : BitVec 64) (seed : List (BitVec 8)) (m : Nat)
    (hm : 8 ≤ m) (hm1 : m ≤ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216230#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = vec)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x21 : s.readReg64 (.gpr 21#5) = seedp)
    (x24 : s.readReg64 (.gpr 24#5) = 32#64)
    (next : ∀ t : State, t.pc = 0x216398#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = vec →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 21#5) = seedp →
      t.readReg64 (.gpr 22#5) = 64#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (32*0) →
      t.readReg64 (.gpr 24#5) = 1#64 →
      t.readReg64 (.gpr 25#5) = 0x200290#64 →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 28#5) = 1#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*0)) ∗
       ((s.sp + 448#64) ↦₆₄ 1#64) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*0)) ∗
       (1#64 ↦ₛ stream seed 0) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 440#64) 24 ∗ F) post := by
  have hcode := hMsg16_hasCode
  have nz : BitVec.ofNat 64 m ≠ 0#64 := by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  rw [memRegion_split' (b := (s.sp + 440#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 448#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 456#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z2 => SepWP.exists_elim fun z1 => SepWP.exists_elim fun z0 => ?_

  wp_sym_steps 4
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [stream,List.range_zero,List.flatMap_nil,pointsToBytes_nil,emp_sepConj, wp_norm];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals simp [wp_norm] <;> assumption

end Harness.Sha2.HMsg16
