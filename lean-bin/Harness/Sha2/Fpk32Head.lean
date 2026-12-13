import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Move
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.SeedCtx32IvCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

set_option maxRecDepth 32000 in
set_option maxHeartbeats 48000000 in
theorem firstWords (s : State) (d : Args) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (z0 z1 z2 z3 : BitVec 64)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225934#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 2768#64))
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 248#64))
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 270#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x225a6c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ w0 w1 w2 w3 : BitVec 64, unpack64 w0 = [b0, b1, b2, b3, b4, b5, b6, b7] →
      unpack64 w1 = [b8, b9, b10, b11, b12, b13, b14, b15] →
      unpack64 w2 = [b16, b17, b18, b19, b20, b21, b22, b23] →
      unpack64 w3 = [b24, b25, b26, b27, b28, b29, b30, b31] →
      SepWP Harness.Text.textProg target t
      (((s.sp + 270#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 2768#64) ↦₆₄ w0) ∗
       ((s.sp + 2776#64) ↦₆₄ w1) ∗
       ((s.sp + 2784#64) ↦₆₄ w2) ∗
       ((s.sp + 2792#64) ↦₆₄ w3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 270#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 2768#64) ↦₆₄ z0) ∗
       ((s.sp + 2776#64) ↦₆₄ z1) ∗
       ((s.sp + 2784#64) ↦₆₄ z2) ∗
       ((s.sp + 2792#64) ↦₆₄ z3) ∗ F) post := by
  have hcode := fpk32_hasCode
  have kk := g.kp
  have kl := g.km
  have ne : BitVec.ofNat 32 d.k ≠ 1#32 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,
    BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 78
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ ?_
  · simp [wp_norm,ne]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,x19,x20,x25,x28]
  · simp [wp_norm]
  · simp; exact SeedCtx32.le_bytes b0 b1 b2 b3 b4 b5 b6 b7
  · simp; exact SeedCtx32.le_bytes b8 b9 b10 b11 b12 b13 b14 b15
  · simp; exact SeedCtx32.le_bytes b16 b17 b18 b19 b20 b21 b22 b23
  · simp; exact SeedCtx32.le_bytes b24 b25 b26 b27 b28 b29 b30 b31

end Harness.Sha2.Fpk32
