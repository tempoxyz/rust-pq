import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.Kg24Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk24Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk24Marshal
import Harness.Sha2.Xpk24Seal
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

/-- Both parity branches rejoin at the SHA-512 length stores. -/
theorem combine (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 : BitVec 64)
    (ti : Nat) (seed : BitVec 64) (pk : List (BitVec 8)) (auth : List (BitVec 8)) (authn : auth.length = 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (if ti % 2 = 1 then 0x2205c0#64 else 0x220790#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 375#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 55#64)
    (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x2206d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Cursor t q j r extra →
      SepWP Harness.Text.textProg target t
      ((q ↦ₛ auth) ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 304#64) 128 ∗
       ((s.sp + 4592#64) ↦ₛ C512.enc64 (Spec.SHA512.compress (seedSt512 pk) ((if ti % 2 = 1 then pairBlk (adc layer tree 2#32 0#32 h i) auth (asBytes w0 w1 w2) else pairBlk (adc layer tree 2#32 0#32 h i) (asBytes w0 w1 w2) auth)))) ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 304#64) 128 ∗
       (q ↦ₛ auth) ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post := by
  by_cases ho : ti % 2 = 1
  · rw [ite_eq_left ho] at hpc
    refine Harness.Sha2.Sched.pre_eq ?_ (formOdd hmc hms s q j r extra layer tree h i w0 w1 w2 auth authn
      (((s.sp + 32#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) target post hpc hrun hal x0 x1 x2 curr ?_)
    · frame_perm
    intro t tp tr ta ts tv tc
    refine Harness.Sha2.Sched.pre_eq ?_ (compress_pair hmc hms t q seed j r extra pk (adc layer tree 2#32 0#32 h i) auth (asBytes w0 w1 w2)
      (adc_length ..) authn (asBytes_length ..) ((q ↦ₛ auth) ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗ F)
      target post tp tr ta (carry_cursor tc) ?_)
    · rw [ts]; frame_perm
    intro u upc ur ua us uv uc
    rw [ts] at us ⊢
    refine Harness.Sha2.Sched.pre_eq ?_ (next u upc ur ua us (uv.trans tv) uc)
    rw [ite_eq_left ho]
    frame_perm
  · rw [ite_eq_right ho] at hpc
    refine Harness.Sha2.Sched.pre_eq ?_ (formEven hmc hms s q j r extra layer tree h i w0 w1 w2 auth authn
      (((s.sp + 32#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) target post hpc hrun hal x0 x1 x2 curr ?_)
    · frame_perm
    intro t tp tr ta ts tv tc
    refine Harness.Sha2.Sched.pre_eq ?_ (compress_pair hmc hms t q seed j r extra pk (adc layer tree 2#32 0#32 h i) (asBytes w0 w1 w2) auth
      (adc_length ..) (asBytes_length ..) authn ((q ↦ₛ auth) ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗ F)
      target post tp tr ta (carry_cursor tc) ?_)
    · rw [ts]; frame_perm
    intro u upc ur ua us uv uc
    rw [ts] at us ⊢
    refine Harness.Sha2.Sched.pre_eq ?_ (next u upc ur ua us (uv.trans tv) uc)
    rw [ite_eq_right ho]
    frame_perm

end Harness.Sha2.Xpk24
