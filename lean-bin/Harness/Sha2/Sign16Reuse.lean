import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Phase
import Harness.Sha2.Sign16Tail
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
/-- Repartition the inliner's stack at the FORS/hypertree boundary. The
only forest result consumed as a value by the next signer is the root. -/
theorem recycle (sp P out ptr : BitVec 64) (z : Info) (bytes : List (BitVec 8))
    (a k cap i hp : Nat) :
    (sp ↦₆₄ (sp + 352#64)) ∗
       ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
       ((sp + 24#64) ↦₆₄ P) ∗
       ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((sp + 40#64) ↦₆₄ out) ∗
       ((sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 68#64) 4 ∗
       memRegion (sp + 72#64) 4 ∗
       memRegion (sp + 76#64) 4 ∗
       ((sp + 80#64) ↦₆₄ BitVec.ofNat 64 (signedForest z bytes a k).length) ∗
       memRegion (sp + 88#64) 4 ∗
       memRegion (sp + 92#64) 4 ∗
       memRegion (sp + 96#64) 4 ∗
       memRegion (sp + 100#64) 12 ∗
       memRegion (sp + 112#64) 4 ∗
       memRegion (sp + 116#64) 12 ∗
       memRegion (sp + 128#64) 4 ∗
       memRegion (sp + 132#64) 12 ∗
       memRegion (sp + 144#64) 4 ∗
       memRegion (sp + 148#64) 12 ∗
       memRegion (sp + 160#64) 4 ∗
       memRegion (sp + 164#64) 12 ∗
       memRegion (sp + 176#64) 4 ∗
       memRegion (sp + 180#64) 12 ∗
       memRegion (sp + 200#64) 4 ∗
       memRegion (sp + 204#64) 4 ∗
       ((sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (sp + 216#64) 4 ∗
       memRegion (sp + 220#64) 4 ∗
       memRegion (sp + 224#64) 4 ∗
       memRegion (sp + 228#64) 12 ∗
       memRegion (sp + 240#64) 4 ∗
       memRegion (sp + 244#64) 12 ∗
       memRegion (sp + 256#64) 4 ∗
       memRegion (sp + 260#64) 12 ∗
       memRegion (sp + 272#64) 4 ∗
       memRegion (sp + 276#64) 12 ∗
       ((sp + 352#64) ↦₆₄ z.tree) ∗
       ((sp + 360#64) ↦₃₂ 0#32) ∗
       ((sp + 364#64) ↦₃₂ 3#32) ∗
       ((sp + 368#64) ↦₃₂ z.kp) ∗
       memRegion (sp + 496#64) 24 ∗
       ((sp + 520#64) ↦ₛ (forestPK z bytes a k)) ∗
       ((sp + 536#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((sp + 544#64) ↦₆₄ ptr) ∗
       ((sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((signedForest z bytes a k).length)) ∗
       ((sp + 560#64) ↦₆₄ z.tree) ∗
       ((sp + 568#64) ↦₃₂ 0#32) ∗
       ((sp + 572#64) ↦₃₂ 3#32) ∗
       ((sp + 576#64) ↦₃₂ z.kp) ∗
       memRegion (sp + 580#64) 4268 ∗
       memRegion (sp + 4848#64) 256 ∗
       memRegion (sp + 5104#64) 4032 ∗
       memRegion (sp + 9144#64) 8 ⊢
    memRegion sp 4 ∗
       memRegion (sp + 40#64) 8 ∗
       ((sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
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
       memRegion (sp + 152#64) 8 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 168#64) 8 ∗
       memRegion (sp + 176#64) 8 ∗
       memRegion (sp + 184#64) 8 ∗
       memRegion (sp + 200#64) 8 ∗
       ((sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (sp + 216#64) 8 ∗
       memRegion (sp + 224#64) 8 ∗
       memRegion (sp + 232#64) 8 ∗
       memRegion (sp + 240#64) 8 ∗
       memRegion (sp + 248#64) 8 ∗
       memRegion (sp + 256#64) 8 ∗
       memRegion (sp + 264#64) 8 ∗
       memRegion (sp + 272#64) 8 ∗
       memRegion (sp + 280#64) 8 ∗
       memRegion (sp + 496#64) 8 ∗
       memRegion (sp + 504#64) 8 ∗
       memRegion (sp + 512#64) 8 ∗
       ((sp + 520#64) ↦ₛ (forestPK z bytes a k)) ∗
       memRegion (sp + 536#64) 24 ∗
       memRegion (sp + 560#64) 4288 ∗
       memRegion (sp + 4848#64) 4288 ∗
       memRegion (sp + 9144#64) 4 ∗
       memRegion (sp + 4#64) 4 ∗
       memRegion (sp + 16#64) 24 ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 68#64) 4 ∗
       memRegion (sp + 352#64) 20 ∗
       memRegion (sp + 9148#64) 4 := by
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion sp ((sp + 352#64))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 16#64) (BitVec.ofNat 64 bytes.length)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 24#64) (P)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 32#64) (BitVec.ofNat 64 i)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 40#64) (out)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 80#64) (BitVec.ofNat 64 (signedForest z bytes a k).length)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 352#64) (z.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 360#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 364#64) (3#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 368#64) (z.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 536#64) (BitVec.ofNat 64 cap)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 544#64) (ptr)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 552#64) (BitVec.ofNat 64 ((signedForest z bytes a k).length))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 560#64) (z.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 568#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 572#64) (3#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 576#64) (z.kp)) ?_
  refine Entails.of_eq ?_
  rw [memRegion_split' (b := sp) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 4#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 100#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 116#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 132#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 148#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 164#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 180#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 228#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 244#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 260#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 276#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 496#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 504#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 504#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 9144#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 9148#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [memRegion_split' (b := (sp + 16#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 76#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 100#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 116#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 148#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 180#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 204#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 220#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 228#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 244#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 260#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 276#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 352#64)) (N := 20) (n := 8) (k := 12)
      (b' := (sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 360#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 364#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 364#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 536#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 544#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 552#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 560#64)) (N := 4288) (n := 8) (k := 4280)
      (b' := (sp + 568#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 568#64)) (N := 4280) (n := 4) (k := 4276)
      (b' := (sp + 572#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 572#64)) (N := 4276) (n := 4) (k := 4272)
      (b' := (sp + 576#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 576#64)) (N := 4272) (n := 4) (k := 4268)
      (b' := (sp + 580#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4848#64)) (N := 4288) (n := 256) (k := 4032)
      (b' := (sp + 5104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

end Harness.Sha2.Sign16
