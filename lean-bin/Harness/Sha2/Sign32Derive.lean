import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Append
import Harness.Sha2.Sign32Fill
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 22000 in
set_option maxHeartbeats 26000000 in
theorem prepareWords (s : State) (d : Info) (ti : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223a14#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ti)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8)) ++ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))))
    (next : ∀ t : State, t.pc = 0x223aa0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = (s.sp + 680#64) →
      t.readReg64 (.gpr 9#5) = 48#64 →
      t.readReg64 (.gpr 17#5) = (s.sp + 616#64) → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 620#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 624#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 628#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 632#64) ↦₃₂ (0#8 ++ 0#8 ++ (BitVec.ofNat 32 ti).extractLsb' 24 8 ++ (BitVec.ofNat 32 ti).extractLsb' 16 8)) ∗
       ((s.sp + 636#64) ↦₃₂ ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8))) ∗
       ((s.sp + 640#64) ↦₃₂ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) ∗
       ((s.sp + 644#64) ↦₃₂ ((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8))) ∗
       ((s.sp + 648#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 652#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8))) ∗
       ((s.sp + 656#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 660#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8))) ∗
       ((s.sp + 664#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 668#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 672#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 676#64) ↦₃₂ 0x3b0#32) ∗
       ((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 616#64) 64 ∗
       ((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 616#64)) (N := 64) (n := 4) (k := 60)
      (b' := (s.sp + 620#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 620#64)) (N := 60) (n := 4) (k := 56)
      (b' := (s.sp + 624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 624#64)) (N := 56) (n := 4) (k := 52)
      (b' := (s.sp + 628#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 628#64)) (N := 52) (n := 4) (k := 48)
      (b' := (s.sp + 632#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 632#64)) (N := 48) (n := 4) (k := 44)
      (b' := (s.sp + 636#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 636#64)) (N := 44) (n := 4) (k := 40)
      (b' := (s.sp + 640#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 640#64)) (N := 40) (n := 4) (k := 36)
      (b' := (s.sp + 644#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 644#64)) (N := 36) (n := 4) (k := 32)
      (b' := (s.sp + 648#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 648#64)) (N := 32) (n := 4) (k := 28)
      (b' := (s.sp + 652#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 652#64)) (N := 28) (n := 4) (k := 24)
      (b' := (s.sp + 656#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 656#64)) (N := 24) (n := 4) (k := 20)
      (b' := (s.sp + 660#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 660#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 664#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 664#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 668#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 668#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 672#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 672#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 676#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z676 => ?_
  refine SepWP.exists_elim fun z672 => ?_
  refine SepWP.exists_elim fun z668 => ?_
  refine SepWP.exists_elim fun z664 => ?_
  refine SepWP.exists_elim fun z660 => ?_
  refine SepWP.exists_elim fun z656 => ?_
  refine SepWP.exists_elim fun z652 => ?_
  refine SepWP.exists_elim fun z648 => ?_
  refine SepWP.exists_elim fun z644 => ?_
  refine SepWP.exists_elim fun z640 => ?_
  refine SepWP.exists_elim fun z636 => ?_
  refine SepWP.exists_elim fun z632 => ?_
  refine SepWP.exists_elim fun z628 => ?_
  refine SepWP.exists_elim fun z624 => ?_
  refine SepWP.exists_elim fun z620 => ?_
  refine SepWP.exists_elim fun z616 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (fill s d ti z616 z620 z624 z628 z632 z636 z640 z644 z648 z652 z656 z660 z664 z668 z672 z676 z224 z232
    F target post hpc hrun hal x19 x22 vec8 ?_)
  · try frame_perm
  intro t b616 b620 b624 b628 b632 b636 b640 b644 b648 b652 b656 b660 b664 b668 b672 b676 tp tr ta ts y8 y9 y17 kt h616 h620 h624 h628 h632 h636 h640 h644 h648 h652 h656 h660 h664 h668 h672 h676
  subst h616 h620 h624 h628 h632 h636 h640 h644 h648 h652 h656 h660 h664 h668 h672 h676
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts y8 y9 y17 kt)
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 224#64) ((((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 232#64) ((((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))))) ?_
  exact Entails.of_eq (by first | rfl | frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem derive (s : State) (d : Info) (ti : Nat) (g : Valid d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223a14#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ti)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8))))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (iv d).2.1) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8)) ++ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))))
    (next : ∀ (t : State) (r : Spec.SHA256.State), t.pc = 0x223b88#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      FBatch32.secret d ti = [((r.1 + (iv d).1)).extractLsb' 24 8, ((r.1 + (iv d).1)).extractLsb' 16 8, ((r.1 + (iv d).1)).extractLsb' 8 8, ((r.1 + (iv d).1)).extractLsb' 0 8,
      ((r.2.1 + (iv d).2.1)).extractLsb' 24 8, ((r.2.1 + (iv d).2.1)).extractLsb' 16 8, ((r.2.1 + (iv d).2.1)).extractLsb' 8 8, ((r.2.1 + (iv d).2.1)).extractLsb' 0 8,
      ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 24 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 16 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 8 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 24 8, ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 16 8, ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 8 8, ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 0 8] →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 r.1 →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.1 →
      t.readReg64 (.gpr 19#5) = BitVec.setWidth 64 r.2.2.1 →
      t.readReg64 (.gpr 24#5) = BitVec.setWidth 64 r.2.2.2.1 →
      t.readReg64 (.gpr 27#5) = BitVec.setWidth 64 r.2.2.2.2.1 →
      t.readReg64 (.gpr 26#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      t.readReg64 (.gpr 28#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.1 →
      t.readReg64 (.gpr 29#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.2 → KeepRegsV [20#5, 21#5, 23#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 616#64) 256 ∗
       ((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 184#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 616#64) 64 ∗
       ((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       ((s.sp + 680#64) ↦ₛ List.replicate 192 0#8) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 184#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) post := by
  refine prepareWords s d ti _ target post hpc hrun hal x19 x22 vec8 ?_
  intro u up ur ua us u8 u9 u17 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (compute u (FBatch32.raw d ti) (iv d)
    (((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗ F) target post up ur ua (by rw [us];exact u8) u9
    (by rw [us];exact u17) ((ku.1 25#5 (by decide)).trans x25) ?_)
  · rw [us,initWords s d ti g];frame_perm
  intro t r tp tr ta ts eq rc ha0 he0 kt
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := rc
  refine Harness.Sha2.Sched.pre_eq ?_ (next t r tp tr ta (ts.trans us) (sk_value d ti r eq)
    s0 ha0 s2 s3 s4 he0 s6 s7
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us];frame_perm

end Harness.Sha2.Sign32
