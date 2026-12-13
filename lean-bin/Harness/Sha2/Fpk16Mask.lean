import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16B2b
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

abbrev Decoded (s : State) (d : Args) : Prop :=
  s.readReg64 (.gpr 8#5) = 4#64 ∧
  s.readReg64 (.gpr 20#5) = 0#64 ∧
  s.readReg64 (.gpr 21#5) = 0#64 ∧
  s.readReg64 (.gpr 22#5) = 0#64 ∧
  s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.md.length ∧
  s.readReg64 (.gpr 27#5) = d.mdp ∧
  s.readReg64 (.gpr 23#5) = 0#64 ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (2 ^ d.a - 1) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k ∧
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1) ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k

set_option maxHeartbeats 20000000 in
theorem mask (s : State) (d : Args) (z : BitVec 32)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216be8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x216c50#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Decoded t d → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 280#64) ↦₃₂ BitVec.ofNat 32 (d.a)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 280#64) ↦₃₂ z) ∗ F) post := by
  have hcode := fpk16_hasCode
  have ha := g.am
  have hmask : ∀ a ≤ 14, BitVec.setWidth 64 (BitVec.ofNat 32 a) &&& 31#64 = BitVec.ofNat 64 a := by decide
  wp_sym_steps 15
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try simp only [wp_norm,Shake.Fpk24.w32_of d.a (by omega),hmask _ ha]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Shake.Fpk16.mask_val d.a (by omega),Shake.Fpk24.add1] <;>
      first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.Fpk16
