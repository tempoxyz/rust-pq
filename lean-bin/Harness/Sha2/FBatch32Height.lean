import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32TierRun
import Harness.Sha2.FBatch16ParentHeight
import Harness.Shake.Fpk24Tree
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def Height (s : State) (d : Info) (m : Nat) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 20#5) = (s.sp + 13568#64) ∧
      s.readReg64 (.gpr 24#5) = (s.sp + 14208#64) ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m ∧
      s.readReg64 (.gpr 16#5) = (s.sp + 9472#64)


def Level (sp : BitVec 64) (d : Info) (i z h : Nat) : SepProp :=
  Spilled sp d ∗
       ((sp + 56#64) ↦₆₄ firstWord d) ∗
       memRegion (sp + 176#64) 80 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (sp + 13568#64) 640 ∗
       memRegion (sp + 14208#64) 640 ∗
       ((sp + 24#64) ↦₆₄ prefixWord d) ∗
       ((sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       memRegion (sp + 128#64) 8 ∗
       memRegion (sp + 152#64) 8 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 168#64) 4

private theorem mask : ∀ k, k ≤ 7 →
    BitVec.setWidth 64 (BitVec.setWidth 32 (rev32_64
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 k) &&& 2147418112#64))) <<< 48 =
        BitVec.setWidth 64 (be32 (BitVec.ofNat 32 k)) <<< 48 := by decide

private theorem hi (x : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (be32 x) >>> 16)) =
      hiHeight x := by
  unfold hiHeight
  bv_slice

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem openHeight (s : State) (d : Info) (h i z a m : Nat) (hu : h < z) (hz : z ≤ 7) (base : a = i*2^(z-(h+1))) (pos : 0 < m) (hm : m ≤ 64) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229864#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Height s d (2*m))
    (next : ∀ t : State, t.pc = 0x2298ac#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Step t d m 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x21, x16⟩ := r
  have halve : BitVec.ofNat 64 (2*m) >>> 1 = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.reducePow];omega
  have nz : BitVec.ofNat 64 m ≠ 0#64 := by
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  have xs := FBatch16.Reduce.shiftByDifference i z h a hu hz base (by omega)
  have lo := Shake.Fpk24.w32_of (h+1) (by omega)
  have w := Shake.Fpk24.w32_of z (by omega)
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  wp_sym_steps 2
  try simp only [nz,beq_iff_eq,ite_false]
  wp_sym_steps 16
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Vec.rvbe,Shake.Fpk16.tr64,
      mask (h+1) (by omega),hi,secondWord,base]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Reduce

end Harness.Sha2.FBatch32
