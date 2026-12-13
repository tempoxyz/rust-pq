import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16PathNode
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.Kg16Top
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem pathNext (s : State) (hp j len : Nat) (hh : hp ≤ 9) (hj : j < hp)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x214d24#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 j)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = (if j+1=hp then 0x214d64#64 else 0x214cdc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j+1) →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (len+16) → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 (len+16)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post := by
  have hcode := sign16_hasCode
  have jb := tr64 j
  have hb := tr64 hp
  have inc : BitVec.setWidth 64 (BitVec.ofNat 32 j + 1#32) = BitVec.ofNat 64 (j+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add];omega
  have step : BitVec.ofNat 64 len + 16#64 = BitVec.ofNat 64 (len+16) := (BitVec.ofNat_add ..).symm
  have test : (BitVec.ofNat 32 hp != BitVec.ofNat 32 j + 1#32) = !decide (j+1=hp) := by
    by_cases last : j+1=hp
    · subst hp;rw [BitVec.ofNat_add];simp
    simp only [last,decide_false,Bool.not_false,bne_iff_ne,ne_eq,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,BitVec.toNat_add];omega
  wp_sym_steps 5
  rw [step]
  by_cases last : j+1=hp
  · simp only [last,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
    wp_sym_steps 1
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm,last]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm,last]
    · simp [wp_norm]
    · refine ⟨fun j hj => ?_, trivial, ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]
  · refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm,last]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · refine ⟨fun j hj => ?_, trivial, ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]

theorem pathFirst (s : State) (hp : Nat) (hp0 : 0 < hp) (hh : hp ≤ 9)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x214cd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)

    (next : ∀ t : State, t.pc = 0x214cdc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp → KeepRegsV [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) post := by
  have hcode := sign16_hasCode
  have nz : BitVec.setWidth 32 (BitVec.ofNat 64 hp) ≠ 0#32 := by
    bv_omega
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign16
