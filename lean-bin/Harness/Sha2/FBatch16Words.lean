import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Regs
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

private theorem shr8 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 8) = v >>> 8 := by bv_slice

private theorem shr16 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 16) = v >>> 16 := by bv_slice

private theorem shr24 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 24) = v >>> 24 := by bv_slice

set_option maxRecDepth 18000 in
set_option maxHeartbeats 35000000 in
theorem loadWords (s : State) (d : Info) (i z : Nat) (f : Fits i z) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b088#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = d.tree)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 d.kp)
    (x22 : s.readReg64 (.gpr 22#5) = (s.sp + 8432#64))
    (x23 : s.readReg64 (.gpr 23#5) = (s.sp + 8944#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)

    (next : ∀ t : State, t.pc = 0x21b108#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = 6#64 →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (i*2^z) →
      t.readReg64 (.gpr 22#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 23#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 24#5) = 48#64 →
      t.readReg64 (.gpr 26#5) = 0#64 →
      t.readReg64 (.gpr 27#5) = 0#64 →
      t.readReg64 (.gpr 28#5) = 128#64 →
      t.readReg64 (.gpr 29#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 28#64) 4 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 204#64) 4 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       Tables ∗ F) post := by
  have hcode := fBatch16_hasCode
  have lim := f.range (Nat.zero_le z)
  rw [Nat.sub_zero] at lim
  have within : i*2^z < 2^32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lim
  have ls := Shake.Fpk16.lsl_val i z (by omega) within
  have sw : BitVec.setWidth 64 (BitVec.ofNat 32 (i*2^z)) = BitVec.ofNat 64 (i*2^z) :=
    Shake.Fpk24.w64_of32 _ within
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z204 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z196 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z28 => ?_
  simp only [Tables,sepConj_assoc] at next ⊢
  wp_sym_steps 32
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk16.tr64,Vec.rvbe,shr8,shr16,shr24]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm,x22] <;> first | assumption | rfl
  · simp only [wp_norm,x23] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.FBatch16
