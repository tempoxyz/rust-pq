import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32
arm64_proof_prelude

/-- Stack budget down to the batched tail branch, at any admitted height. -/
def size (z : Nat) := 15744 + 304*(z-7)

def forsSpec (z : Nat) : Spec (Info × BitVec 64 × Nat) where
  pre := fun (d,out,i) s =>
    ⌜d.Reg out i z s ∧ Valid d 32 ∧ Fits i z ∧ z < 32⌝ ∗
      d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       memRegion out 32
  post := fun (d,out,i) s _ =>
    d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       (out ↦ₛ node d z i)

theorem enterLevel (s : State) (z : Nat) (hz : z < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224a70#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (x3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 z)
    (next : ∀ t : State, t.pc = (if z < 8 then 0x224a78#64 else 0x224a7c#64) →
      t.status = .Running → t.spAligned = true → t.sp = s.sp →
      (∀ r, t.readReg64 r = s.readReg64 r) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fors32_hasCode
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,BitVec.ule,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : z < 2^32)]
    split <;> split <;> first | rfl | omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · intro j;simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Fors32
