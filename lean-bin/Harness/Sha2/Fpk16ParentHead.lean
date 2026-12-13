import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentCopy
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.SeedCtx24IvCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

set_option maxRecDepth 32000 in
set_option maxHeartbeats 48000000 in
theorem firstWords (s : State) (d : Args) (j : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (z0 z1 : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216f54#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 2784#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k))
    (x27 : s.readReg64 (.gpr 27#5) = (s.sp + 544#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x217008#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d j 1 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ w0 w1 : BitVec 64, unpack64 w0 = [b0, b1, b2, b3, b4, b5, b6, b7] →
      unpack64 w1 = [b8, b9, b10, b11, b12, b13, b14, b15] →
      SepWP Harness.Text.textProg target t
      (((s.sp + 566#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗

       ((s.sp + 3064#64) ↦₆₄ w0) ∗
       ((s.sp + 3072#64) ↦₆₄ w1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 566#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗

       ((s.sp + 3064#64) ↦₆₄ z0) ∗
       ((s.sp + 3072#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := fpk16_hasCode
  have kk := g.kp
  have kl := g.km
  have ne : BitVec.ofNat 32 d.k ≠ 1#32 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,
    BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 42
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ ?_ ?_
  · simp [wp_norm,ne]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_,?_,?_,?_,?_,?_,fun bad => (bad rfl).elim⟩ <;>
      simp [wp_norm,x21,x24,x25,x27,x28,Shake.Fpk16.w64_of32 d.k (by omega)]
  · simp [wp_norm]
  · simp; exact SeedCtx24.le_bytes b0 b1 b2 b3 b4 b5 b6 b7
  · simp; exact SeedCtx24.le_bytes b8 b9 b10 b11 b12 b13 b14 b15


end Path

end Harness.Sha2.Fpk16
