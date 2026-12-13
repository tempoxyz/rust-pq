import Harness.Sha2.Fpk32Code
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
theorem pro (s : State) (d : Args) (w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64)
    (z0 z24 z32 z56 z152 z160 z192 z200 z248 z256 z264 z1072 : BitVec 64) (z44 : BitVec 32)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224dc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 d.a)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k)
    (x3 : s.readReg64 (.gpr 3#5) = d.sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 d.sig.length)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x7 : s.readReg64 (.gpr 7#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x224f18#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 5264#64) →
      t.readReg64 (.gpr 5#5) = d.mdp →
      t.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length →
      t.readReg64 (.gpr 24#5) = d.out →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp - 5264#64) ↦₆₄ 0#64) ∗
       (((s.sp - 5264#64) + 24#64) ↦₆₄ d.ctx) ∗
       (((s.sp - 5264#64) + 32#64) ↦₆₄ d.ap) ∗
       (((s.sp - 5264#64) + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (((s.sp - 5264#64) + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       (((s.sp - 5264#64) + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (((s.sp - 5264#64) + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       (((s.sp - 5264#64) + 192#64) ↦₆₄ d.sigp) ∗
       (((s.sp - 5264#64) + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (((s.sp - 5264#64) + 248#64) ↦₆₄ 0#64) ∗
       (((s.sp - 5264#64) + 256#64) ↦₆₄ 4#64) ∗
       (((s.sp - 5264#64) + 264#64) ↦₆₄ 0#64) ∗
       (((s.sp - 5264#64) + 1072#64) ↦₆₄ 0#64) ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Saved s.sp w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 ∗
       ((s.sp - 5264#64) ↦₆₄ z0) ∗
       (((s.sp - 5264#64) + 24#64) ↦₆₄ z24) ∗
       (((s.sp - 5264#64) + 32#64) ↦₆₄ z32) ∗
       (((s.sp - 5264#64) + 44#64) ↦₃₂ z44) ∗
       (((s.sp - 5264#64) + 56#64) ↦₆₄ z56) ∗
       (((s.sp - 5264#64) + 152#64) ↦₆₄ z152) ∗
       (((s.sp - 5264#64) + 160#64) ↦₆₄ z160) ∗
       (((s.sp - 5264#64) + 192#64) ↦₆₄ z192) ∗
       (((s.sp - 5264#64) + 200#64) ↦₆₄ z200) ∗
       (((s.sp - 5264#64) + 248#64) ↦₆₄ z248) ∗
       (((s.sp - 5264#64) + 256#64) ↦₆₄ z256) ∗
       (((s.sp - 5264#64) + 264#64) ↦₆₄ z264) ∗
       (((s.sp - 5264#64) + 1072#64) ↦₆₄ z1072) ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post := by
  have hcode := fpk32_hasCode
  have ha := g.am
  have hk := g.km
  have k1 := g.kp
  have nz : BitVec.ofNat 32 d.k ≠ 0#32 := by
    intro e;have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this;omega
  simp only [Saved,sepConj_assoc] at next ⊢
  wp_sym_steps 25
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk16.swN d.a (by omega),
      Shake.Fpk24.w32_of d.k (by omega),Shake.Fpk24.w64_of32 d.k (by omega),Shake.Fpk24.add1]
    try ac_rfl
  · simp [wp_norm,Shake.Fpk24.w32_of d.k (by omega),Shake.Fpk24.w64_of32 d.k (by omega)]
    intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this;omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm];exact spAligned_sub _ _ hal
  all_goals simp only [wp_norm,Shake.Fpk16.swN d.k (by omega),Shake.Fpk16.swN d.a (by omega)] <;>
    first | assumption | rfl

end Harness.Sha2.Fpk32
