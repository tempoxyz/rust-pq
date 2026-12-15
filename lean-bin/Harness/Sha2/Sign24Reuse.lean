import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Phase
import Harness.Sha2.Sign24Tail
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
/-- Repartition the inliner's stack at the FORS/hypertree boundary. The
only forest result consumed as a value by the next signer is the root. -/
theorem recycle (sp P out ptr : BitVec 64) (z : Info) (bytes : List (BitVec 8))
    (a k cap i hp : Nat) :
    (sp ↦₆₄ (sp + 464#64)) ∗
       ((sp + 24#64) ↦₆₄ out) ∗
       ((sp + 32#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((sp + 48#64) ↦₆₄ P) ∗
       memRegion (sp + 60#64) 4 ∗
       memRegion (sp + 64#64) 8 ∗
       memRegion (sp + 72#64) 8 ∗
       memRegion (sp + 84#64) 4 ∗
       memRegion (sp + 88#64) 4 ∗
       memRegion (sp + 92#64) 4 ∗
       memRegion (sp + 96#64) 8 ∗
       memRegion (sp + 104#64) 8 ∗
       memRegion (sp + 120#64) 4 ∗
       memRegion (sp + 124#64) 4 ∗
       memRegion (sp + 128#64) 8 ∗
       memRegion (sp + 136#64) 4 ∗
       memRegion (sp + 140#64) 4 ∗
       memRegion (sp + 144#64) 4 ∗
       memRegion (sp + 148#64) 12 ∗
       memRegion (sp + 160#64) 4 ∗
       memRegion (sp + 164#64) 12 ∗
       memRegion (sp + 176#64) 4 ∗
       memRegion (sp + 180#64) 12 ∗
       memRegion (sp + 192#64) 8 ∗
       memRegion (sp + 200#64) 8 ∗
       memRegion (sp + 208#64) 8 ∗
       memRegion (sp + 216#64) 8 ∗
       memRegion (sp + 224#64) 8 ∗
       memRegion (sp + 232#64) 8 ∗
       memRegion (sp + 240#64) 8 ∗
       ((sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (sp + 256#64) 4 ∗
       memRegion (sp + 260#64) 4 ∗
       memRegion (sp + 268#64) 4 ∗
       memRegion (sp + 272#64) 4 ∗
       memRegion (sp + 276#64) 12 ∗
       memRegion (sp + 288#64) 4 ∗
       memRegion (sp + 292#64) 12 ∗
       memRegion (sp + 304#64) 4 ∗
       memRegion (sp + 308#64) 12 ∗
       memRegion (sp + 320#64) 4 ∗
       memRegion (sp + 324#64) 12 ∗
       memRegion (sp + 336#64) 8 ∗
       memRegion (sp + 344#64) 8 ∗
       memRegion (sp + 352#64) 8 ∗
       memRegion (sp + 360#64) 8 ∗
       memRegion (sp + 368#64) 8 ∗
       memRegion (sp + 376#64) 8 ∗
       ((sp + 464#64) ↦₆₄ z.tree) ∗
       ((sp + 472#64) ↦₃₂ 0#32) ∗
       ((sp + 476#64) ↦₃₂ 3#32) ∗
       ((sp + 480#64) ↦₃₂ z.kp) ∗
       memRegion (sp + 616#64) 24 ∗
       ((sp + 640#64) ↦ₛ (forestPK z bytes a k)) ∗
       ((sp + 664#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((sp + 672#64) ↦₆₄ ptr) ∗
       ((sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((signedForest z bytes a k).length)) ∗
       ((sp + 688#64) ↦₆₄ z.tree) ∗
       ((sp + 696#64) ↦₃₂ 0#32) ∗
       ((sp + 700#64) ↦₃₂ 3#32) ∗
       ((sp + 704#64) ↦₃₂ z.kp) ∗
       memRegion (sp + 708#64) 4268 ∗
       memRegion (sp + 4976#64) 256 ∗
       memRegion (sp + 5232#64) 4032 ⊢
    memRegion sp 4 ∗
       memRegion (sp + 24#64) 8 ∗
       ((sp + 32#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((sp + 48#64) ↦₆₄ P) ∗
       memRegion (sp + 120#64) 8 ∗
       memRegion (sp + 128#64) 8 ∗
       memRegion (sp + 136#64) 8 ∗
       memRegion (sp + 144#64) 8 ∗
       memRegion (sp + 152#64) 8 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 168#64) 8 ∗
       memRegion (sp + 176#64) 8 ∗
       memRegion (sp + 184#64) 8 ∗
       memRegion (sp + 192#64) 8 ∗
       memRegion (sp + 200#64) 8 ∗
       memRegion (sp + 208#64) 8 ∗
       memRegion (sp + 216#64) 8 ∗
       memRegion (sp + 224#64) 8 ∗
       memRegion (sp + 232#64) 8 ∗
       memRegion (sp + 240#64) 8 ∗
       ((sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (sp + 256#64) 8 ∗
       memRegion (sp + 268#64) 4 ∗
       memRegion (sp + 272#64) 8 ∗
       memRegion (sp + 280#64) 8 ∗
       memRegion (sp + 288#64) 8 ∗
       memRegion (sp + 296#64) 8 ∗
       memRegion (sp + 304#64) 8 ∗
       memRegion (sp + 312#64) 8 ∗
       memRegion (sp + 320#64) 8 ∗
       memRegion (sp + 328#64) 8 ∗
       memRegion (sp + 616#64) 8 ∗
       memRegion (sp + 624#64) 8 ∗
       memRegion (sp + 632#64) 8 ∗
       ((sp + 640#64) ↦ₛ (forestPK z bytes a k)) ∗
       memRegion (sp + 664#64) 24 ∗
       memRegion (sp + 688#64) 4288 ∗
       memRegion (sp + 4976#64) 4288 ∗
       memRegion (sp + 4#64) 4 ∗
       memRegion (sp + 60#64) 20 ∗
       memRegion (sp + 84#64) 28 ∗
       memRegion (sp + 336#64) 48 ∗
       memRegion (sp + 464#64) 20 := by
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion sp ((sp + 464#64))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 24#64) (out)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 464#64) (z.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 472#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 476#64) (3#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 480#64) (z.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 664#64) (BitVec.ofNat 64 cap)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 672#64) (ptr)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 680#64) (BitVec.ofNat 64 ((signedForest z bytes a k).length))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (sp + 688#64) (z.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 696#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 700#64) (3#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (sp + 704#64) (z.kp)) ?_
  refine Entails.of_eq ?_
  rw [memRegion_split' (b := sp) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 4#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 148#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 164#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 180#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 276#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 292#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 308#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 324#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 616#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 624#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 632#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [memRegion_split' (b := (sp + 60#64)) (N := 20) (n := 4) (k := 16)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 84#64)) (N := 28) (n := 4) (k := 24)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 24) (n := 4) (k := 20)
      (b' := (sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 92#64)) (N := 20) (n := 4) (k := 16)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 124#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 148#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 180#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 260#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 276#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 288#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 292#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 304#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 308#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 320#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 324#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 336#64)) (N := 48) (n := 8) (k := 40)
      (b' := (sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 344#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 352#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 360#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 368#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 464#64)) (N := 20) (n := 8) (k := 12)
      (b' := (sp + 472#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 472#64)) (N := 12) (n := 4) (k := 8)
      (b' := (sp + 476#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 476#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 664#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 672#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 672#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 680#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 688#64)) (N := 4288) (n := 8) (k := 4280)
      (b' := (sp + 696#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 696#64)) (N := 4280) (n := 4) (k := 4276)
      (b' := (sp + 700#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 700#64)) (N := 4276) (n := 4) (k := 4272)
      (b' := (sp + 704#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 704#64)) (N := 4272) (n := 4) (k := 4268)
      (b' := (sp + 708#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4976#64)) (N := 4288) (n := 256) (k := 4032)
      (b' := (sp + 5232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

end Harness.Sha2.Sign24
