import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Shift
import Harness.Sha2.FBatch32Regs
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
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
    (hpc : s.pc = 0x228d58#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x9 : s.readReg64 (.gpr 9#5) = rev64 d.tree >>> 56)
    (x10 : s.readReg64 (.gpr 10#5) = BitVec.setWidth 64 (be32 d.kp))
    (x12 : s.readReg64 (.gpr 12#5) = rev64 d.tree)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (v0 : s.readVReg128 0#5 = ((rev64 d.tree >>> 40) ++ (rev64 d.tree >>> 32)))
    (v1 : s.readVReg128 1#5 = ((rev64 d.tree >>> 24) ++ (rev64 d.tree >>> 16)))
    (v2 : s.readVReg128 2#5 = ((rev64 d.tree >>> 8) ++ rev64 d.tree))
    (v3 : s.readVReg128 3#5 = ((rev64 d.tree >>> 56) ++ (rev64 d.tree >>> 48)))
    (next : ∀ t : State, t.pc = 0x228da8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = 0x200000#64 →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z) →
      t.readReg64 (.gpr 22#5) = 0#64 →
      t.readReg64 (.gpr 23#5) = 0#64 →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (i*2^z) →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (be32 d.kp >>> 8) →
      t.readReg64 (.gpr 26#5) = rev64 d.tree →
      t.readReg64 (.gpr 28#5) = 176#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗ F) post := by
  have hcode := fBatch32_hasCode
  have lim := f.range (Nat.zero_le z)
  rw [Nat.sub_zero] at lim
  have within : i*2^z < 2^32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lim
  have ls := Shake.Fpk16.lsl_val i z (by omega) within
  have sw : BitVec.setWidth 64 (BitVec.ofNat 32 (i*2^z)) = BitVec.ofNat 64 (i*2^z) :=
    Shake.Fpk24.w64_of32 _ within
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z36 => ?_
  refine SepWP.exists_elim fun z24 => ?_

  wp_sym_steps 20
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk16.tr64,shr16,shr24]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm,x21] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp only [wp_norm,sw] <;> first | assumption | rfl
  · simp only [wp_norm,shr8] <;> first | assumption | rfl
  · simp only [wp_norm]
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,id_pure,id_bind,
      Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd]
    try simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,List.nil_append,List.cons_append,Nat.reduceMul]
    clear hpc hrun hal hcode next x9 x10 x12 x20 x21 x24 v0 v1 v2 v3
    try lanes
    all_goals try bv_slice
  · simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.FBatch32
