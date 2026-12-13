import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Append
import Harness.Sha2.Sign16Fill
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 22000 in
set_option maxHeartbeats 26000000 in
theorem prepareWords (s : State) (d : Info) (ti : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2151a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ti)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))))
    (next : ∀ t : State, t.pc = 0x21520c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = (s.sp + 4912#64) →
      t.readReg64 (.gpr 9#5) = 48#64 →
      t.readReg64 (.gpr 19#5) = (s.sp + 4848#64) → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4848#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 4852#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 4856#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 4860#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 4864#64) ↦₃₂ (0#8 ++ 0#8 ++ (BitVec.ofNat 32 ti).extractLsb' 24 8 ++ (BitVec.ofNat 32 ti).extractLsb' 16 8)) ∗
       ((s.sp + 4868#64) ↦₃₂ ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8))) ∗
       ((s.sp + 4872#64) ↦₃₂ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) ∗
       ((s.sp + 4876#64) ↦₃₂ ((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8))) ∗
       ((s.sp + 4880#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 4884#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 4888#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 4892#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 4896#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 4900#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 4904#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 4908#64) ↦₃₂ 0x330#32) ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4848#64) 64 ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 4848#64)) (N := 64) (n := 4) (k := 60)
      (b' := (s.sp + 4852#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4852#64)) (N := 60) (n := 4) (k := 56)
      (b' := (s.sp + 4856#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4856#64)) (N := 56) (n := 4) (k := 52)
      (b' := (s.sp + 4860#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4860#64)) (N := 52) (n := 4) (k := 48)
      (b' := (s.sp + 4864#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4864#64)) (N := 48) (n := 4) (k := 44)
      (b' := (s.sp + 4868#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4868#64)) (N := 44) (n := 4) (k := 40)
      (b' := (s.sp + 4872#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4872#64)) (N := 40) (n := 4) (k := 36)
      (b' := (s.sp + 4876#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4876#64)) (N := 36) (n := 4) (k := 32)
      (b' := (s.sp + 4880#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4880#64)) (N := 32) (n := 4) (k := 28)
      (b' := (s.sp + 4884#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4884#64)) (N := 28) (n := 4) (k := 24)
      (b' := (s.sp + 4888#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4888#64)) (N := 24) (n := 4) (k := 20)
      (b' := (s.sp + 4892#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4892#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 4896#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4896#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 4900#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4900#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 4904#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4904#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 4908#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4908 => ?_
  refine SepWP.exists_elim fun z4904 => ?_
  refine SepWP.exists_elim fun z4900 => ?_
  refine SepWP.exists_elim fun z4896 => ?_
  refine SepWP.exists_elim fun z4892 => ?_
  refine SepWP.exists_elim fun z4888 => ?_
  refine SepWP.exists_elim fun z4884 => ?_
  refine SepWP.exists_elim fun z4880 => ?_
  refine SepWP.exists_elim fun z4876 => ?_
  refine SepWP.exists_elim fun z4872 => ?_
  refine SepWP.exists_elim fun z4868 => ?_
  refine SepWP.exists_elim fun z4864 => ?_
  refine SepWP.exists_elim fun z4860 => ?_
  refine SepWP.exists_elim fun z4856 => ?_
  refine SepWP.exists_elim fun z4852 => ?_
  refine SepWP.exists_elim fun z4848 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (fill s d ti z4848 z4852 z4856 z4860 z4864 z4868 z4872 z4876 z4880 z4884 z4888 z4892 z4896 z4900 z4904 z4908
    F target post hpc hrun hal x19 x20 x23 vec8 ?_)
  · try frame_perm
  intro t b4848 b4852 b4856 b4860 b4864 b4868 b4872 b4876 b4880 b4884 b4888 b4892 b4896 b4900 b4904 b4908 tp tr ta ts y8 y9 y19 kt h4848 h4852 h4856 h4860 h4864 h4868 h4872 h4876 h4880 h4884 h4888 h4892 h4896 h4900 h4904 h4908
  subst h4848 h4852 h4856 h4860 h4864 h4868 h4872 h4876 h4880 h4884 h4888 h4892 h4896 h4900 h4904 h4908
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts y8 y9 y19 kt)

  exact Entails.of_eq (by first | rfl | frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem derive (s : State) (d : Info) (ti : Nat) (g : Valid d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2151a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ti)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))))
    (next : ∀ (t : State) (r : Spec.SHA256.State), t.pc = 0x2152fc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      FBatch16.secret d ti = [((r.1 + (iv d).1)).extractLsb' 24 8, ((r.1 + (iv d).1)).extractLsb' 16 8, ((r.1 + (iv d).1)).extractLsb' 8 8, ((r.1 + (iv d).1)).extractLsb' 0 8,
      ((r.2.1 + (iv d).2.1)).extractLsb' 24 8, ((r.2.1 + (iv d).2.1)).extractLsb' 16 8, ((r.2.1 + (iv d).2.1)).extractLsb' 8 8, ((r.2.1 + (iv d).2.1)).extractLsb' 0 8,
      ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 24 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 16 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 8 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 0 8] →
      t.readReg64 (.gpr 20#5) = BitVec.setWidth 64 r.1 →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.1 →
      t.readReg64 (.gpr 23#5) = BitVec.setWidth 64 r.2.2.1 →
      t.readReg64 (.gpr 27#5) = BitVec.setWidth 64 r.2.2.2.1 → KeepRegsV [19#5, 21#5, 22#5, 24#5, 26#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 4848#64) 256 ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 68#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 224#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 240#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4848#64) 64 ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 4912#64) ↦ₛ List.replicate 192 0#8) ∗
       ((s.sp + 68#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 224#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 240#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) post := by
  refine prepareWords s d ti _ target post hpc hrun hal x19 x20 x23 vec8 ?_
  intro u up ur ua us u8 u9 u19 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (compute u (FBatch16.raw d ti) (iv d)
    (((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗ F) target post up ur ua (by rw [us];exact u8) u9
    (by rw [us];exact u19)  ?_)
  · rw [us,initWords s d ti g];frame_perm
  intro t r tp tr ta ts eq rc ha0 he0 kt
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := rc
  refine Harness.Sha2.Sched.pre_eq ?_ (next t r tp tr ta (ts.trans us) (sk_value d ti r eq)
    s0 ha0 s2 s3
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us];frame_perm

end Harness.Sha2.Sign16
