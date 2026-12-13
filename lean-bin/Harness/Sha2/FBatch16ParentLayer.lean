import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentRun
import Harness.Sha2.FBatch16ParentOpen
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

namespace Reduce

set_option maxHeartbeats 14000000 in
theorem advance (s : State) (h z m : Nat) (hu : h < z) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bd24#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 8432#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 8944#64))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1))
    (x29 : s.readReg64 (.gpr 29#5) = 176#64)
    (next : ∀ t : State, t.pc = (if h+1=z then 0x21bd28#64 else 0x21bb34#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 26#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1+1) →
      t.readReg64 (.gpr 29#5) = 176#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fBatch16_hasCode
  have e : BitVec.ofNat 32 z = BitVec.ofNat 32 (h+1) ↔ h+1=z := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have plus : BitVec.setWidth 64 (BitVec.ofNat 32 (h+1) + 1#32) = BitVec.ofNat 64 (h+1+1) := by
    rw [Chain16.ofNat_succ32,Shake.Fpk24.w64_of32 _ (by omega)]
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,Shake.Fpk24.w32_of z (by omega),Shake.Fpk24.w32_of (h+1) (by omega),e]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm,x19]
  · simp only [wp_norm,x21]
  · simp only [wp_norm,x22]
  · simp only [wp_norm,x23]
  · simp only [wp_norm,x26]
  · simp only [wp_norm,Shake.Fpk24.w32_of (h+1) (by omega),plus]
  · simp only [wp_norm,x29]
  · simp [wp_norm]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 18000 in
theorem layer (s : State) (d : Info) (i h a m z : Nat) (xs ys : List (BitVec 32)) (hx : xs.length = 128) (hy : ys.length = 128) (hu : h < z) (hz : z ≤ 7) (pos : 0 < m) (hm : m ≤ 64) (lim : a+m < 2^32) (base : a = i*2^(z-(h+1)))
    (hms : MemsetOk) (hmc : MemcpyOk) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 8432#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2*m))
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 8944#64))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1))
    (x29 : s.readReg64 (.gpr 29#5) = 176#64)
    (next : ∀ t : State, t.pc = (if h+1=z then 0x21bd28#64 else 0x21bb34#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 26#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1+1) →
      t.readReg64 (.gpr 29#5) = 176#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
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
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       memRegion (s.sp + 52#64) 4 ∗
       memRegion (s.sp + 64#64) 64 ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       memRegion (s.sp + 240#64) 8192 ∗
       Tier s.sp d (h+1) a m ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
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
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       memRegion (s.sp + 52#64) 4 ∗
       memRegion (s.sp + 64#64) 64 ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2*m)) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 xs) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 ys) ∗
       memRegion (s.sp + 240#64) 8192 ∗
       Tier s.sp d h (2*a) (2*m) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (readyLane s d i h a m z hu hz pos hm lim base
    (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 xs) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 ys) ∗
       memRegion (s.sp + 240#64) 8192 ∗
       Tier s.sp d h (2*a) (2*m) ∗ F) target post hpc hrun hal x19 x21 x22 x23 x26 x27 x29 ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (runLayer u d h a m z xs ys hx hy (by omega) pos hm lim hms hmc
    (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗ F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v19 v21 v22 v23 v26 v27 v29 cv
  refine advance v h z m hu hz _ target post vp vr va (by rw [vs];exact v19) v21 v22 v23 (by rw [vs];exact v26) v27 v29 ?_
  intro t tp tr ta ts t19 t21 t22 t23 t26 t27 t29 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans (vs.trans us)) (by rw [← us,← vs];exact t19) t21 t22 t23 (by rw [← us,← vs];exact t26) t27 t29 (ct.trans (cv.trans cu)))
  rw [us,Pad,memRegion_split' (b := (s.sp + 64#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 64#64) (BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 72#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 80#64) (BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 88#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 96#64) (BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 104#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 112#64) ((((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 0 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 120#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 52#64) (BitVec.ofNat 32 (h+1))) ?_
  exact Entails.of_eq (by frame_perm)

def Steady (sp : BitVec 64) (d : Info) (i z : Nat) : SepProp :=
  ((sp + 16#64) ↦₆₄ (sp + 9472#64)) ∗
       ((sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((sp + 220#64) ↦₃₂ 0#32) ∗
       memRegion (sp + 52#64) 4 ∗
       memRegion (sp + 64#64) 64 ∗
       ((sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((sp + 40#64) ↦₆₄ d.seed) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt sp 816 ∗
       memRegion (sp + 240#64) 8192

end Reduce

end Harness.Sha2.FBatch16
