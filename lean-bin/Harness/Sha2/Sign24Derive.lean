import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Append
import Harness.Sha2.Sign24Fill
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 22000 in
set_option maxHeartbeats 26000000 in
theorem prepareWords (s : State) (d : Info) (ti : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21ce0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ti)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (vec8 : True)
    (next : ∀ t : State, t.pc = 0x21cea4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = (s.sp + 5040#64) →
      t.readReg64 (.gpr 9#5) = 48#64 →
      t.readReg64 (.gpr 18#5) = (s.sp + 4976#64) → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 4980#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 4984#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 4988#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 4992#64) ↦₃₂ (0#8 ++ 0#8 ++ (BitVec.ofNat 32 ti).extractLsb' 24 8 ++ (BitVec.ofNat 32 ti).extractLsb' 16 8)) ∗
       ((s.sp + 4996#64) ↦₃₂ ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8))) ∗
       ((s.sp + 5000#64) ↦₃₂ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) ∗
       ((s.sp + 5004#64) ↦₃₂ ((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8))) ∗
       ((s.sp + 5008#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 5012#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8))) ∗
       ((s.sp + 5016#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 5020#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 5024#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 5028#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 5032#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 5036#64) ↦₃₂ 0x370#32) ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4976#64) 64 ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 4976#64)) (N := 64) (n := 4) (k := 60)
      (b' := (s.sp + 4980#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4980#64)) (N := 60) (n := 4) (k := 56)
      (b' := (s.sp + 4984#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4984#64)) (N := 56) (n := 4) (k := 52)
      (b' := (s.sp + 4988#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4988#64)) (N := 52) (n := 4) (k := 48)
      (b' := (s.sp + 4992#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4992#64)) (N := 48) (n := 4) (k := 44)
      (b' := (s.sp + 4996#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4996#64)) (N := 44) (n := 4) (k := 40)
      (b' := (s.sp + 5000#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5000#64)) (N := 40) (n := 4) (k := 36)
      (b' := (s.sp + 5004#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5004#64)) (N := 36) (n := 4) (k := 32)
      (b' := (s.sp + 5008#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5008#64)) (N := 32) (n := 4) (k := 28)
      (b' := (s.sp + 5012#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5012#64)) (N := 28) (n := 4) (k := 24)
      (b' := (s.sp + 5016#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5016#64)) (N := 24) (n := 4) (k := 20)
      (b' := (s.sp + 5020#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5020#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 5024#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5024#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 5028#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5028#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 5032#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 5032#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 5036#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z360 => ?_
  refine SepWP.exists_elim fun z352 => ?_
  refine SepWP.exists_elim fun z344 => ?_
  refine SepWP.exists_elim fun z336 => ?_
  refine SepWP.exists_elim fun z5036 => ?_
  refine SepWP.exists_elim fun z5032 => ?_
  refine SepWP.exists_elim fun z5028 => ?_
  refine SepWP.exists_elim fun z5024 => ?_
  refine SepWP.exists_elim fun z5020 => ?_
  refine SepWP.exists_elim fun z5016 => ?_
  refine SepWP.exists_elim fun z5012 => ?_
  refine SepWP.exists_elim fun z5008 => ?_
  refine SepWP.exists_elim fun z5004 => ?_
  refine SepWP.exists_elim fun z5000 => ?_
  refine SepWP.exists_elim fun z4996 => ?_
  refine SepWP.exists_elim fun z4992 => ?_
  refine SepWP.exists_elim fun z4988 => ?_
  refine SepWP.exists_elim fun z4984 => ?_
  refine SepWP.exists_elim fun z4980 => ?_
  refine SepWP.exists_elim fun z4976 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (fill s d ti z4976 z4980 z4984 z4988 z4992 z4996 z5000 z5004 z5008 z5012 z5016 z5020 z5024 z5028 z5032 z5036 z336 z344 z352 z360
    F target post hpc hrun hal x19 x22 vec8 ?_)
  · try frame_perm
  intro t b4976 b4980 b4984 b4988 b4992 b4996 b5000 b5004 b5008 b5012 b5016 b5020 b5024 b5028 b5032 b5036 tp tr ta ts y8 y9 y18 kt h4976 h4980 h4984 h4988 h4992 h4996 h5000 h5004 h5008 h5012 h5016 h5020 h5024 h5028 h5032 h5036
  subst h4976 h4980 h4984 h4988 h4992 h4996 h5000 h5004 h5008 h5012 h5016 h5020 h5024 h5028 h5032 h5036
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts y8 y9 y18 kt)
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 336#64) ((0x0#32 ++ 0x0#32))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 344#64) ((0x370#32 ++ 0x0#32))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 352#64) ((((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 360#64) ((((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))))) ?_
  exact Entails.of_eq (by first | rfl | frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem derive (s : State) (d : Info) (ti : Nat) (g : Valid d 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21ce0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ti)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (vec8 : True)
    (next : ∀ (t : State) (r : Spec.SHA256.State), t.pc = 0x21cf90#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      FBatch24.secret d ti = [((r.1 + (iv d).1)).extractLsb' 24 8, ((r.1 + (iv d).1)).extractLsb' 16 8, ((r.1 + (iv d).1)).extractLsb' 8 8, ((r.1 + (iv d).1)).extractLsb' 0 8,
      ((r.2.1 + (iv d).2.1)).extractLsb' 24 8, ((r.2.1 + (iv d).2.1)).extractLsb' 16 8, ((r.2.1 + (iv d).2.1)).extractLsb' 8 8, ((r.2.1 + (iv d).2.1)).extractLsb' 0 8,
      ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 24 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 16 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 8 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 0 8] →
      t.readReg64 (.gpr 23#5) = BitVec.setWidth 64 r.1 →
      t.readReg64 (.gpr 29#5) = BitVec.setWidth 64 r.2.1 →
      t.readReg64 (.gpr 27#5) = BitVec.setWidth 64 r.2.2.1 →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.2.2.1 →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 r.2.2.2.2.1 →
      t.readReg64 (.gpr 19#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 → KeepRegsV [20#5, 21#5, 24#5, 26#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 4976#64) 256 ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       ((s.sp + 84#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 320#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4976#64) 64 ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       ((s.sp + 5040#64) ↦ₛ List.replicate 192 0#8) ∗
       ((s.sp + 84#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 320#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) post := by
  refine prepareWords s d ti _ target post hpc hrun hal x19 x22 vec8 ?_
  intro u up ur ua us u8 u9 u18 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (compute u (FBatch24.raw d ti) (iv d)
    (((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗ F) target post up ur ua (by rw [us];exact u8) u9
    (by rw [us];exact u18)  ?_)
  · rw [us,initWords s d ti g];frame_perm
  intro t r tp tr ta ts eq rc ha0 he0 kt
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := rc
  refine Harness.Sha2.Sched.pre_eq ?_ (next t r tp tr ta (ts.trans us) (sk_value d ti r eq)
    s0 ha0 s2 s3 s4 he0
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us];frame_perm

end Harness.Sha2.Sign24
