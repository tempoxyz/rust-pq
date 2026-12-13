import Harness.Sha2.Fors16Code
import Harness.Sha2.FBatch16Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors16Address
import Harness.Sha2.ThashPair16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors16
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.FBatch16
arm64_proof_prelude

theorem clip (s : State) (d : Info) (i z : Nat) :
    Ad (s.sp + 32#64) 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i) ∗ (s.sp ↦ₛ node d z (2*i)) ∗
       ((s.sp + 16#64) ↦ₛ node d z (2*i+1)) ∗ memRegion (s.sp + 60#64) 4 ⊢ memRegion s.sp 64 := by
  rw [flatten, memRegion_split' (b := s.sp) (N := 64) (n := 16) (k := 48)
      (b' := (s.sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 48) (n := 16) (k := 32)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 52#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 52#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 60#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := s.sp) (node_len d z (2*i))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 16#64)) (node_len d z (2*i+1))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 32#64) (d.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 40#64) ((3#32 ++ 0#32))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 48#64) (d.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 52#64) (BitVec.ofNat 32 (z+1))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 56#64) (BitVec.ofNat 32 i)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem hashChildren (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (hz : z+1 < 32) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216970#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Hold s d out i (z+1))
    (next : ∀ t : State, t.pc = 0x2169a4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegs [25#5, 26#5, 27#5, 28#5] s t → SepWP Harness.Text.textProg target t
      ((out ↦ₛ node d (z+1) i) ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗
       memRegion s.sp 64 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦ₛ node d z (2*i)) ∗
       ((s.sp + 16#64) ↦ₛ node d z (2*i+1)) ∗
       memRegion (s.sp + 32#64) 28 ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion out 16 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (pointAt s d out i z
    ((s.sp ↦ₛ node d z (2*i)) ∗
       ((s.sp + 16#64) ↦ₛ node d z (2*i+1)) ∗
       memRegion (s.sp + 60#64) 4 ∗
       (d.skp ↦ₛ d.sk) ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Kg16.PairLen ∗
       memRegion out 16 ∗
       stackFrameAt s.sp (size z) ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 ku
  rw [stackPart s.sp z (by omega)]
  refine Harness.Sha2.Sched.pre_eq ?_ (Xmss16.call_pair (ThashPair16.thash_pair_ok hms) u out d.seed
    (s.sp + 32#64) s.sp (s.sp + 16#64) (seedSt d.pk) 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i)
    (node d z (2*i)) (node d z (2*i+1)) (seedSt_length _) (node_len ..) (node_len ..)
    (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       Tables ∗
       memRegion (s.sp + 60#64) 4 ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 416) (size z - 416) ∗ F) _ target post up ur ua ul u0 u1 u2 u3 u4 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) (ku.trans (KeepRegs.of_calleeSaved (by decide) ct)))
  rw [us,stackPart s.sp z (by omega)]
  refine Mgf.ent1 (F := ((out ↦ₛ node d (z+1) i) ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 416) (size z - 416) ∗
       stackFrameAt s.sp 416 ∗ F)) ?_ (clip s d i z) ?_
  · simp only [node,parent,adc,Info.addr];frame_perm
  · exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fors16
