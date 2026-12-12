import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk32Marshal
import Harness.Sha2.Xpk32Combine
import Harness.Sha2.Xpk32Advance
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

private theorem forget (sp : BitVec 64) (i : BitVec 32) (w0 w1 w2 w3 : BitVec 64) :
    ((sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((sp + 40#64) ↦₆₄ w0) ∗
       ((sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((sp + 80#64) ↦₆₄ w1) ∗
       ((sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((sp + 128#64) ↦₆₄ w2) ∗
       ((sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((sp + 176#64) ↦₆₄ w3) ∗
       ((sp + 192#64) ↦₃₂ i) ⊢
    memRegion (sp + 36#64) 4 ∗
       memRegion (sp + 40#64) 8 ∗
       memRegion (sp + 48#64) 8 ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 64#64) 8 ∗
       memRegion (sp + 72#64) 8 ∗
       memRegion (sp + 80#64) 8 ∗
       memRegion (sp + 88#64) 8 ∗
       memRegion (sp + 96#64) 8 ∗
       memRegion (sp + 104#64) 8 ∗
       memRegion (sp + 112#64) 8 ∗
       memRegion (sp + 120#64) 8 ∗
       memRegion (sp + 128#64) 8 ∗
       memRegion (sp + 136#64) 8 ∗
       memRegion (sp + 144#64) 8 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 176#64) 8 ∗
       memRegion (sp + 192#64) 4 := by
  repeat' first | apply sepConj_mono | apply pointsTo64_entails_memRegion | apply pointsTo32_entails_memRegion

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
theorem ascend (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (q : BitVec 64) (ti j r extra : Nat) (w0 w1 w2 w3 : BitVec 64) (len : Nat)
    (layer : BitVec 32) (tree seed : BitVec 64) (pk : List (BitVec 8)) (auth : List (BitVec 8)) (authn : auth.length = 32)
    (ht : ti < 2^32) (hj : j+2 < 2^32) (hr : 0 < r) (hr32 : r < 2^32) (he : 0 < extra) (hl : extra < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2277cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (reg : Header s q ti j r extra w0 w1 w2 w3)
    (next : ∀ t : State, t.pc = (if r = 1 then 0x227974#64 else 0x2277cc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Next t q ti j r extra (up pk layer tree 2#32 0#32 j ti (asBytes w0 w1 w2 w3) auth) →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 4624#64) 64 ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 336#64) 128 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (q ↦ₛ auth) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 4624#64) 64 ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 336#64) 128 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (q ↦ₛ auth) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (descend s q ti j r extra w0 w1 w2 w3 len ht (by omega) he hl
    (memRegion (s.sp + 336#64) 128 ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       (q ↦ₛ auth) ∗
       memRegion (s.sp + 4624#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) target post hpc hrun hal reg ?_)
  · frame_perm
  intro t tp tr ta ts tv  tc

  refine Harness.Sha2.Sched.pre_eq ?_ (combine hmc hms t q j r extra layer tree (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2))
    w0 w1 w2 w3 ti seed pk auth authn (F)
    target post tp tr ta  tc ?_)
  · rw [ts]; frame_perm
  intro u upc ur ua us uv uc
  rw [ts] at us ⊢
  let st := Spec.SHA512.compress (seedSt512 pk) ((if ti % 2 = 1 then pairBlk (adc layer tree 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2))) auth (asBytes w0 w1 w2 w3) else pairBlk (adc layer tree 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2))) (asBytes w0 w1 w2 w3) auth))
  have hst : st.length = 8 := SF.compress_length _ _
  refine Harness.Sha2.Sched.pre_eq ?_ (update u q ti j r extra st hst ht hj hr hr32 he hl
    (((s.sp + 36#64) ↦₃₂ (be32 (BitVec.ofNat 32 (ti/2)) >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 336#64) 128 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (q ↦ₛ auth) ∗ F)
    target post upc ur ua uc ?_)
  · rw [us]; unfold st;frame_perm
  intro v vp vr va vs vv nv
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono
    (forget s.sp (BitVec.ofNat 32 (ti/2)) w0 w1 w2 w3)
    (sepConj_mono_left (Q := ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 336#64) 128 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (q ↦ₛ auth) ∗ F)
      (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 4624#64))
        (by rw [C512.enc64_length,hst] : (C512.enc64 st).length = 64)))) ?_)
  · frame_perm
  simp only [sepConj_assoc]
  exact next v vp vr va vs (vv.trans (uv.trans tv)) nv

end Harness.Sha2.Xpk32
