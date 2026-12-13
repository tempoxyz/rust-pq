import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Prime
import Harness.Sha2.Fpk16Collect
import Harness.Sha2.Fpk16First
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem gatherCore (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217654#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 544#64))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = gStop d.k → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ output d) ∗
       ((s.sp + 3064#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 544#64) ↦ₛ output d) ∗
       memRegion (s.sp + 3064#64) 560 ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗ F) post := by
  have hk := g.kp
  rw [memRegion_split' (b := (s.sp + 3064#64)) (n := 16) (k := 544)
    (b' := (s.sp + 3080#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (prime s d hms (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 336#64) 8 ∗
       ((s.sp + 544#64) ↦ₛ output d) ∗
       memRegion (s.sp + 3064#64) 16 ∗
       F) target post hpc hrun hal x19 x26 x28 ?_)
  · frame_perm
  intro u up ur ua us u19 u20 u21 u26 u28 cu
  rw [← us] at u19 u20 u21
  have el := payload s.sp d 0 (by omega)
  rw [el]
  refine Harness.Sha2.Sched.pre_eq ?_ (firstMove u d (leaf d 0) (leaf_length d 0) g
    (memRegion (s.sp + 3080#64) 544 ∗
       ((s.sp + 544#64) ↦ₛ (output d).take (64*0+22)) ∗
       (((s.sp + 544#64) + BitVec.ofNat 64 (64*0+22+16)) ↦ₛ (output d).drop (64*0+22+16)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       Staged s.sp ∗
       F) target post up ur ua u19 u20 u21 u26 u28 ?_)
  · rw [us];try frame_perm
  intro v vp vr va vs rv cv
  refine Harness.Sha2.Sched.pre_eq ?_ (collect d g hmc (d.k-1) 1 v F target post
    (by decide) (by omega) ?_ vr va rv ?_)
  · rw [vs,us,el,table]
    have e1 : leaves d 1 = leaf d 0 := by simp [leaves,List.range_one]
    rw [e1]
    simp only [Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd]
    ac_rfl
  · rw [ite_eq_right (by omega : 1 ≠ d.k)]
    exact vp
  · rw [vs,us]
    intro t tp tr ta ts rt ct
    exact next t tp tr ta ts rt (ct.trans (cv.trans cu))

set_option maxHeartbeats 16000000 in
theorem back (s : State) (d : Args)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217bb4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (next : ∀ t : State, t.pc = 0x216b64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗ F) post := by
  have hk := g.km
  have hcode := fpk16_hasCode
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals simp [wp_norm,x26,Shake.Fpk16.w64_of32 d.k (by omega)]

set_option maxHeartbeats 16000000 in
theorem gather (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217654#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 544#64))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x216b64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ output d) ∗
       ((s.sp + 3064#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 544#64) ↦ₛ output d) ∗
       memRegion (s.sp + 3064#64) 560 ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (gatherCore s d hms hmc g (((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       F) target post hpc hrun hal x19 x26 x28 ?_)
  · try frame_perm
  intro u up ur ua us ru cu
  obtain ⟨u19, u20, u21, u26, u28, u29⟩ := ru
  unfold gStop at up
  split at up
  · have hk := g.kp
    rw [ite_eq_right (by omega : d.k ≠ 1)] at u20
    refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us u20 u26 u28 u29 cu)
    frame_perm
  refine Harness.Sha2.Sched.pre_eq ?_ (back u d g
    (((s.sp + 544#64) ↦ₛ output d) ∗
       ((s.sp + 3064#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       TableAt s.sp 34 ∗
       F) target post up ur ua u26 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts t20 t26 t28 t29 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) t20 t26 t28 t29 (ct.trans cu))
  rw [us];frame_perm

end Harness.Sha2.Fpk16
