import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Phase
import Harness.Sha2.Sign32Tail
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
/-- Repartition the inliner's stack at the FORS/hypertree boundary. The
only forest result consumed as a value by the next signer is the root. -/
theorem recycle (sp P out ptr : BitVec 64) (z : Info) (bytes : List (BitVec 8))
    (a k cap i hp : Nat) :
    (sp ↦₆₄ (sp + 344#64)) ∗
       ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((sp + 32#64) ↦₆₄ P) ∗
       ((sp + 40#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((sp + 48#64) ↦₆₄ out) ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 64#64) 8 ∗
       memRegion (sp + 76#64) 4 ∗
       memRegion (sp + 80#64) 8 ∗
       memRegion (sp + 88#64) 4 ∗
       memRegion (sp + 92#64) 4 ∗
       memRegion (sp + 96#64) 8 ∗
       memRegion (sp + 104#64) 8 ∗
       memRegion (sp + 124#64) 4 ∗
       memRegion (sp + 128#64) 4 ∗
       memRegion (sp + 132#64) 4 ∗
       memRegion (sp + 136#64) 4 ∗
       memRegion (sp + 140#64) 4 ∗
       memRegion (sp + 144#64) 8 ∗
       memRegion (sp + 152#64) 8 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 168#64) 4 ∗
       memRegion (sp + 172#64) 4 ∗
       memRegion (sp + 176#64) 8 ∗
       memRegion (sp + 184#64) 4 ∗
       memRegion (sp + 188#64) 4 ∗
       memRegion (sp + 192#64) 4 ∗
       memRegion (sp + 196#64) 4 ∗
       ((sp + 200#64) ↦₆₄ ptr) ∗
       memRegion (sp + 208#64) 8 ∗
       memRegion (sp + 216#64) 4 ∗
       memRegion (sp + 220#64) 4 ∗
       memRegion (sp + 224#64) 8 ∗
       memRegion (sp + 232#64) 8 ∗
       memRegion (sp + 240#64) 8 ∗
       memRegion (sp + 248#64) 8 ∗
       ((sp + 344#64) ↦₆₄ z.tree) ∗
       ((sp + 352#64) ↦₃₂ 0#32) ∗
       ((sp + 356#64) ↦₃₂ 3#32) ∗
       ((sp + 360#64) ↦₃₂ z.kp) ∗
       memRegion (sp + 504#64) 24 ∗
       ((sp + 528#64) ↦ₛ (forestPK z bytes a k)) ∗
       ((sp + 560#64) ↦₆₄ z.tree) ∗
       ((sp + 568#64) ↦₃₂ 0#32) ∗
       ((sp + 572#64) ↦₃₂ 3#32) ∗
       ((sp + 576#64) ↦₃₂ z.kp) ∗
       memRegion (sp + 580#64) 8 ∗
       memRegion (sp + 592#64) 24 ∗
       memRegion (sp + 616#64) 256 ∗
       memRegion (sp + 872#64) 4056 ∗
       memRegion (sp + 4936#64) 4 ∗
       memRegion (sp + 4940#64) 4 ⊢
    memRegion sp 4 ∗
       ((sp + 40#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((sp + 48#64) ↦₆₄ out) ∗
       ((sp + 200#64) ↦₆₄ ptr) ∗
       memRegion (sp + 208#64) 8 ∗
       memRegion (sp + 216#64) 8 ∗
       memRegion (sp + 504#64) 8 ∗
       memRegion (sp + 512#64) 8 ∗
       memRegion (sp + 520#64) 8 ∗
       ((sp + 528#64) ↦ₛ (forestPK z bytes a k)) ∗
       memRegion (sp + 560#64) 8 ∗
       memRegion (sp + 568#64) 4 ∗
       memRegion (sp + 572#64) 4 ∗
       memRegion (sp + 576#64) 4 ∗
       memRegion (sp + 580#64) 4 ∗
       memRegion (sp + 584#64) 4 ∗
       memRegion (sp + 592#64) 24 ∗
       memRegion (sp + 616#64) 4288 ∗
       memRegion (sp + 4904#64) 24 ∗
       memRegion (sp + 4936#64) 8 ∗
       memRegion (sp + 4#64) 4 ∗
       memRegion (sp + 24#64) 16 ∗
       memRegion (sp + 56#64) 16 ∗
       memRegion (sp + 76#64) 36 ∗
       memRegion (sp + 124#64) 76 ∗
       memRegion (sp + 224#64) 32 ∗
       memRegion (sp + 344#64) 20 := by
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion sp ((sp + 344#64))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 24#64) (BitVec.ofNat 64 i)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 32#64) (P)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 344#64) (z.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 352#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 356#64) (3#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 360#64) (z.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 560#64) (z.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 568#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 572#64) (3#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 576#64) (z.kp)) ?_
  refine Entails.of_eq ?_
  rw [memRegion_split' (b := sp) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 4#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 504#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 512#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 520#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 580#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 584#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 872#64)) (N := 4056) (n := 4032) (k := 24)
      (b' := (sp + 4904#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [memRegion_split' (b := (sp + 24#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 76#64)) (N := 36) (n := 4) (k := 32)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 24) (n := 4) (k := 20)
      (b' := (sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 92#64)) (N := 20) (n := 4) (k := 16)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 124#64)) (N := 76) (n := 4) (k := 72)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 72) (n := 4) (k := 68)
      (b' := (sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 132#64)) (N := 68) (n := 4) (k := 64)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 64) (n := 4) (k := 60)
      (b' := (sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 140#64)) (N := 60) (n := 4) (k := 56)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 56) (n := 8) (k := 48)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 48) (n := 8) (k := 40)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 32) (n := 4) (k := 28)
      (b' := (sp + 172#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 172#64)) (N := 28) (n := 4) (k := 24)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 184#64)) (N := 16) (n := 4) (k := 12)
      (b' := (sp + 188#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 188#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 196#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 220#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 344#64)) (N := 20) (n := 8) (k := 12)
      (b' := (sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 352#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 356#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 356#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 616#64)) (N := 4288) (n := 256) (k := 4032)
      (b' := (sp + 872#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4936#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 4940#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

end Harness.Sha2.Sign32
