import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16DRun
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 15000000 in
theorem writeLast (s : State) (out : BitVec 64) (prev r : Spec.SHA256.State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215c44#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x3 : s.readReg64 (.gpr 3#5) = BitVec.setWidth 64 r.1)
    (x0 : s.readReg64 (.gpr 0#5) = BitVec.setWidth 64 r.2.1)
    (x12 : s.readReg64 (.gpr 12#5) = BitVec.setWidth 64 r.2.2.1)
    (x10 : s.readReg64 (.gpr 10#5) = BitVec.setWidth 64 r.2.2.2.1)
    (x13 : s.readReg64 (.gpr 13#5) = BitVec.setWidth 64 prev.1)
    (x11 : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 prev.2.1)
    (x9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 prev.2.2.1)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 prev.2.2.2.1)
    (next : ∀ t : State, t.pc = 0x215ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ out) ∗
       (out ↦ₛ [(r.1 + prev.1).extractLsb' 24 8, (r.1 + prev.1).extractLsb' 16 8, (r.1 + prev.1).extractLsb' 8 8, (r.1 + prev.1).extractLsb' 0 8, (r.2.1 + prev.2.1).extractLsb' 24 8, (r.2.1 + prev.2.1).extractLsb' 16 8, (r.2.1 + prev.2.1).extractLsb' 8 8, (r.2.1 + prev.2.1).extractLsb' 0 8, (r.2.2.1 + prev.2.2.1).extractLsb' 24 8, (r.2.2.1 + prev.2.2.1).extractLsb' 16 8, (r.2.2.1 + prev.2.2.1).extractLsb' 8 8, (r.2.2.1 + prev.2.2.1).extractLsb' 0 8, (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 24 8, (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 16 8, (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 8 8, (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 0 8]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ out) ∗
       memRegion out 16 ∗ F) post := by
  have hcode := prfMsg16_hasCode
  rw [memRegion_split' (b := out) (N := 16) (n := 1) (k := 15)
      (b' := (out + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := (out + 1#64)) (N := 15) (n := 1) (k := 14)
      (b' := (out + 2#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 2#64)) (N := 14) (n := 1) (k := 13)
      (b' := (out + 3#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 3#64)) (N := 13) (n := 1) (k := 12)
      (b' := (out + 4#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 4#64)) (N := 12) (n := 1) (k := 11)
      (b' := (out + 5#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 5#64)) (N := 11) (n := 1) (k := 10)
      (b' := (out + 6#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 6#64)) (N := 10) (n := 1) (k := 9)
      (b' := (out + 7#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 7#64)) (N := 9) (n := 1) (k := 8)
      (b' := (out + 8#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 8#64)) (N := 8) (n := 1) (k := 7)
      (b' := (out + 9#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 9#64)) (N := 7) (n := 1) (k := 6)
      (b' := (out + 10#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 10#64)) (N := 6) (n := 1) (k := 5)
      (b' := (out + 11#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 11#64)) (N := 5) (n := 1) (k := 4)
      (b' := (out + 12#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 12#64)) (N := 4) (n := 1) (k := 3)
      (b' := (out + 13#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 13#64)) (N := 3) (n := 1) (k := 2)
      (b' := (out + 14#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 14#64)) (N := 2) (n := 1) (k := 1)
      (b' := (out + 15#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_one,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z15 => ?_
  refine SepWP.exists_elim fun z14 => ?_
  refine SepWP.exists_elim fun z13 => ?_
  refine SepWP.exists_elim fun z12 => ?_
  refine SepWP.exists_elim fun z11 => ?_
  refine SepWP.exists_elim fun z10 => ?_
  refine SepWP.exists_elim fun z9 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z7 => ?_
  refine SepWP.exists_elim fun z6 => ?_
  refine SepWP.exists_elim fun z5 => ?_
  refine SepWP.exists_elim fun z4 => ?_
  refine SepWP.exists_elim fun z3 => ?_
  refine SepWP.exists_elim fun z2 => ?_
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  have make : ∀ (t : State) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8), t.pc = 0x215ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      d0 = (r.1 + prev.1).extractLsb' 24 8 →
      d1 = (r.1 + prev.1).extractLsb' 16 8 →
      d2 = (r.1 + prev.1).extractLsb' 8 8 →
      d3 = (r.1 + prev.1).extractLsb' 0 8 →
      d4 = (r.2.1 + prev.2.1).extractLsb' 24 8 →
      d5 = (r.2.1 + prev.2.1).extractLsb' 16 8 →
      d6 = (r.2.1 + prev.2.1).extractLsb' 8 8 →
      d7 = (r.2.1 + prev.2.1).extractLsb' 0 8 →
      d8 = (r.2.2.1 + prev.2.2.1).extractLsb' 24 8 →
      d9 = (r.2.2.1 + prev.2.2.1).extractLsb' 16 8 →
      d10 = (r.2.2.1 + prev.2.2.1).extractLsb' 8 8 →
      d11 = (r.2.2.1 + prev.2.2.1).extractLsb' 0 8 →
      d12 = (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 24 8 →
      d13 = (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 16 8 →
      d14 = (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 8 8 →
      d15 = (r.2.2.2.1 + prev.2.2.2.1).extractLsb' 0 8 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ out) ∗
       (out ↦₈ d0) ∗
       ((out + 1#64) ↦₈ d1) ∗
       ((out + 2#64) ↦₈ d2) ∗
       ((out + 3#64) ↦₈ d3) ∗
       ((out + 4#64) ↦₈ d4) ∗
       ((out + 5#64) ↦₈ d5) ∗
       ((out + 6#64) ↦₈ d6) ∗
       ((out + 7#64) ↦₈ d7) ∗
       ((out + 8#64) ↦₈ d8) ∗
       ((out + 9#64) ↦₈ d9) ∗
       ((out + 10#64) ↦₈ d10) ∗
       ((out + 11#64) ↦₈ d11) ∗
       ((out + 12#64) ↦₈ d12) ∗
       ((out + 13#64) ↦₈ d13) ∗
       ((out + 14#64) ↦₈ d14) ∗
       ((out + 15#64) ↦₈ d15) ∗ F) post := by
    intro t d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 tp tr ta ts ct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ct)
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  simp only [sepConj_assoc] at make ⊢
  wp_sym_steps 40
  refine make _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  all_goals try simp only [wp_norm,db0,db8,db16,db24]

end Harness.Sha2.PrfMsg16
