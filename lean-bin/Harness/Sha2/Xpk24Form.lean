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
import Harness.Sha2.Xpk24Clear
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem formOdd (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 : BitVec 64)
    (auth : List (BitVec 8)) (authn : auth.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2205c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 375#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 55#64)
    (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x2206a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 350#64) ↦ₛ (asBytes w0 w1 w2)) ∗
       ((s.sp + 326#64) ↦ₛ auth) ∗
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
       (q ↦ₛ auth) ∗
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 304#64) 128 ∗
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
       (q ↦ₛ auth) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (clearOdd hms s q j r extra h i w0
    (((s.sp + 252#64) ↦₃₂ layer) ∗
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
       memRegion (s.sp + 304#64) 22 ∗
       memRegion (s.sp + 350#64) 24 ∗
       memRegion (s.sp + 326#64) 24 ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗
       (q ↦ₛ auth) ∗ F)
    target post hpc hrun hal x0 x1 x2 curr ?_)
  · rw [memRegion_split' (b := (s.sp + 304#64)) (N := 128) (n := 22) (k := 106)
      (b' := (s.sp + 326#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 326#64)) (N := 106) (n := 24) (k := 82)
      (b' := (s.sp + 350#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 350#64)) (N := 82) (n := 24) (k := 58)
      (b' := (s.sp + 374#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 374#64)) (N := 58) (n := 1) (k := 57)
      (b' := (s.sp + 375#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 375#64)) (N := 57) (n := 55) (k := 2)
      (b' := (s.sp + 430#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t tp tr ta ts tv tc
  refine Harness.Sha2.Sched.pre_eq ?_ (addressOdd t q j r extra layer tree h i w0 w1 w2
    (memRegion (s.sp + 326#64) 24 ∗
       (q ↦ₛ auth) ∗
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗
       memRegion (s.sp + 350#64) 24 ∗ F) target post tp tr ta tc ?_)
  · rw [ts];frame_perm
  intro u upc ur ua us uv ul u0 u1 u2 uc
  rw [ts] at us u0 ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (SkBlocks24.call_memcpy24 hmc u (s.sp + 326#64) q auth authn
    (((s.sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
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
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗
       memRegion (s.sp + 350#64) 24 ∗ F)
    0x22064c#64 target post upc ur ua ul u0 u1 u2 ?_)
  · frame_perm
  intro v vp vr va vs cs _
  have vc := keep_carry uc cs
  have vu := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  rw [us] at vs
  refine Harness.Sha2.Sched.pre_eq ?_ (rightHalf v q j r extra h i w0 w1 w2
    (((s.sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       (q ↦ₛ auth) ∗
       ((s.sp + 326#64) ↦ₛ auth) ∗
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗ F) target post vp vr va vc ?_)
  · rw [vs];frame_perm
  intro z zp zr za zs zv zc
  rw [vs] at zs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next z zp zr za zs (zv.trans (vu.trans (uv.trans tv))) zc)
  frame_perm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem formEven (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 : BitVec 64)
    (auth : List (BitVec 8)) (authn : auth.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220790#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 375#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 55#64)
    (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x2206a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 326#64) ↦ₛ (asBytes w0 w1 w2)) ∗
       ((s.sp + 350#64) ↦ₛ auth) ∗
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
       (q ↦ₛ auth) ∗
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 304#64) 128 ∗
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
       (q ↦ₛ auth) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (clearEven hms s q j r extra h i w0
    (((s.sp + 252#64) ↦₃₂ layer) ∗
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
       memRegion (s.sp + 304#64) 22 ∗
       memRegion (s.sp + 326#64) 24 ∗
       memRegion (s.sp + 350#64) 24 ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗
       (q ↦ₛ auth) ∗ F)
    target post hpc hrun hal x0 x1 x2 curr ?_)
  · rw [memRegion_split' (b := (s.sp + 304#64)) (N := 128) (n := 22) (k := 106)
      (b' := (s.sp + 326#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 326#64)) (N := 106) (n := 24) (k := 82)
      (b' := (s.sp + 350#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 350#64)) (N := 82) (n := 24) (k := 58)
      (b' := (s.sp + 374#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 374#64)) (N := 58) (n := 1) (k := 57)
      (b' := (s.sp + 375#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 375#64)) (N := 57) (n := 55) (k := 2)
      (b' := (s.sp + 430#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t tp tr ta ts tv tc
  refine Harness.Sha2.Sched.pre_eq ?_ (addressEven t q j r extra layer tree h i w0 w1 w2
    (memRegion (s.sp + 350#64) 24 ∗
       (q ↦ₛ auth) ∗
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗ F) target post tp tr ta tc ?_)
  · rw [ts];frame_perm
  intro u upc ur ua us uv ul u0 u1 u2 uc
  rw [ts] at us u0 ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (SkBlocks24.call_memcpy24 hmc u (s.sp + 350#64) q auth authn
    (((s.sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 326#64) ↦ₛ (asBytes w0 w1 w2)) ∗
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
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗ F)
    0x220878#64 target post upc ur ua ul u0 u1 u2 ?_)
  · frame_perm
  intro v vp vr va vs cs _
  have vc := keep_carry uc cs
  have vu := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  rw [us] at vs
  refine join_even v q j r extra h i w0 _ target post vp vr va vc ?_
  intro z zp zr za zs zv zc
  rw [vs] at zs
  refine Harness.Sha2.Sched.pre_eq ?_ (next z zp zr za zs (zv.trans (vu.trans (uv.trans tv))) zc)
  frame_perm


end Harness.Sha2.Xpk24
