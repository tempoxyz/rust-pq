import Harness.Sha2.Fpk16Code
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
theorem pro (s : State) (d : Args) (w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 wd : BitVec 64)
    (z0 z264 z272 z288 z296 z304 z536 z544 z552 z560 z3688 : BitVec 64) (z316 : BitVec 32)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2169bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 d.a)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k)
    (x3 : s.readReg64 (.gpr 3#5) = d.sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 d.sig.length)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x7 : s.readReg64 (.gpr 7#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x216be8#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 3792#64) →
      t.readReg64 (.gpr 5#5) = d.mdp →
      t.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp - 3792#64) ↦₆₄ 0#64) ∗
       (((s.sp - 3792#64) + 264#64) ↦₆₄ d.out) ∗
       (((s.sp - 3792#64) + 272#64) ↦₆₄ d.ctx) ∗
       (((s.sp - 3792#64) + 288#64) ↦₆₄ d.ap) ∗
       (((s.sp - 3792#64) + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       (((s.sp - 3792#64) + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (((s.sp - 3792#64) + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (((s.sp - 3792#64) + 536#64) ↦₆₄ d.sigp) ∗
       (((s.sp - 3792#64) + 544#64) ↦₆₄ 0#64) ∗
       (((s.sp - 3792#64) + 552#64) ↦₆₄ 4#64) ∗
       (((s.sp - 3792#64) + 560#64) ↦₆₄ 0#64) ∗
       (((s.sp - 3792#64) + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       ((s.sp - 112#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Saved s.sp w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 ∗
       ((s.sp - 112#64) ↦₆₄ wd) ∗
       ((s.sp - 3792#64) ↦₆₄ z0) ∗
       (((s.sp - 3792#64) + 264#64) ↦₆₄ z264) ∗
       (((s.sp - 3792#64) + 272#64) ↦₆₄ z272) ∗
       (((s.sp - 3792#64) + 288#64) ↦₆₄ z288) ∗
       (((s.sp - 3792#64) + 296#64) ↦₆₄ z296) ∗
       (((s.sp - 3792#64) + 304#64) ↦₆₄ z304) ∗
       (((s.sp - 3792#64) + 316#64) ↦₃₂ z316) ∗
       (((s.sp - 3792#64) + 536#64) ↦₆₄ z536) ∗
       (((s.sp - 3792#64) + 544#64) ↦₆₄ z544) ∗
       (((s.sp - 3792#64) + 552#64) ↦₆₄ z552) ∗
       (((s.sp - 3792#64) + 560#64) ↦₆₄ z560) ∗
       (((s.sp - 3792#64) + 3688#64) ↦₆₄ z3688) ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post := by
  have hcode := fpk16_hasCode
  have ha := g.am
  have hk := g.km
  have k1 := g.kp
  have nz : BitVec.ofNat 32 d.k ≠ 0#32 := by
    intro e;have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this;omega
  simp only [Saved,sepConj_assoc] at next ⊢
  wp_sym_steps 25
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk16.swN d.a (by omega),
      Shake.Fpk24.w32_of d.k (by omega),Shake.Fpk24.w64_of32 d.k (by omega)]
    try ac_rfl
  · simp [wp_norm,Shake.Fpk24.w32_of d.k (by omega),Shake.Fpk24.w64_of32 d.k (by omega)]
    intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this;omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm];exact spAligned_sub _ _ hal
  all_goals simp only [wp_norm,Shake.Fpk16.swN d.k (by omega),Shake.Fpk16.swN d.a (by omega)] <;>
    first | assumption | rfl

end Harness.Sha2.Fpk16
