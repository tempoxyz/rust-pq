import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Digest
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 13000 in
theorem words (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ((s.sp + 144#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) =
      ((s.sp + 144#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 152#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 160#64) ↦₆₄ (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16)) ∗
       ((s.sp + 168#64) ↦₆₄ (b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24)) := by
  have dec (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
      unpack64 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    simp only [unpack64,List.cons.injEq,and_true];repeat' apply And.intro
    all_goals bv_slice
  simp only [pointsTo64_eq_pointsToBytes,dec,pointsToBytes_cons,pointsToBytes_nil,
    sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem dArray (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    cellsO (s.sp + 688#64) 0 (arr (Spec.SHA256.blockWords (lastBlock [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])) 0) =
      ((s.sp + 688#64) ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
       ((s.sp + 696#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗
       ((s.sp + 704#64) ↦₆₄ ((b20 ++ b21 ++ b22 ++ b23) ++ (b16 ++ b17 ++ b18 ++ b19))) ∗
       ((s.sp + 712#64) ↦₆₄ ((b28 ++ b29 ++ b30 ++ b31) ++ (b24 ++ b25 ++ b26 ++ b27))) ∗
       ((s.sp + 720#64) ↦₆₄ 0x80000000#64) ∗
       ((s.sp + 728#64) ↦₃₂ 0#32) ∗
       ((s.sp + 732#64) ↦₃₂ 0#32) ∗
       ((s.sp + 736#64) ↦₃₂ 0#32) ∗
       ((s.sp + 740#64) ↦₃₂ 0#32) ∗
       ((s.sp + 744#64) ↦₃₂ 0#32) ∗
       ((s.sp + 748#64) ↦₃₂ 768#32) ∗
      ((s.sp + 752#64) ↦ₛ List.replicate 192 0#8) := by
  rw [show (lastBlock [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,128#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,3#8,0#8] by rfl,HMsg16.asWords]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  rw [SeedCtx16.pair_r (a := (s.sp + 728#64)) (b := (s.sp + 732#64)) (by rw [BitVec.add_assoc];rfl),
    SeedCtx16.pair_r (a := (s.sp + 736#64)) (b := (s.sp + 740#64)) (by rw [BitVec.add_assoc];rfl),
    SeedCtx16.pair_r (a := (s.sp + 744#64)) (b := (s.sp + 748#64)) (by rw [BitVec.add_assoc];rfl)]
  rfl

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
theorem padDigest (s : State) (hms : MemsetOk) (din : List (BitVec 8)) (h : din.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215ab4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x215b04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = (s.sp + 752#64) →
      t.readReg64 (.gpr 8#5) = 48#64 → KeepRegsV [22#5, 29#5, 28#5, 25#5, 26#5, 23#5, 27#5, 24#5, 21#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 144#64) ↦ₛ din) ∗
       cellsO (s.sp + 688#64) 0 (arr (Spec.SHA256.blockWords (lastBlock din)) 0) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 144#64) ↦ₛ din) ∗
       memRegion (s.sp + 688#64) 256 ∗ F) post := by
  have hcode := prfMsg16_hasCode
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8, din = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] :=
    match din, h with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  rw [words,memRegion_split' (b := (s.sp + 688#64)) (N := 256) (n := 8) (k := 248)
      (b' := (s.sp + 696#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 696#64)) (N := 248) (n := 8) (k := 240)
      (b' := (s.sp + 704#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 704#64)) (N := 240) (n := 8) (k := 232)
      (b' := (s.sp + 712#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 712#64)) (N := 232) (n := 8) (k := 224)
      (b' := (s.sp + 720#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 720#64)) (N := 224) (n := 8) (k := 216)
      (b' := (s.sp + 728#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 728#64)) (N := 216) (n := 4) (k := 212)
      (b' := (s.sp + 732#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 732#64)) (N := 212) (n := 4) (k := 208)
      (b' := (s.sp + 736#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 736#64)) (N := 208) (n := 4) (k := 204)
      (b' := (s.sp + 740#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 740#64)) (N := 204) (n := 4) (k := 200)
      (b' := (s.sp + 744#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 744#64)) (N := 200) (n := 4) (k := 196)
      (b' := (s.sp + 748#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 748#64)) (N := 196) (n := 4) (k := 192)
      (b' := (s.sp + 752#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z748 => ?_
  refine SepWP.exists_elim fun z744 => ?_
  refine SepWP.exists_elim fun z740 => ?_
  refine SepWP.exists_elim fun z736 => ?_
  refine SepWP.exists_elim fun z732 => ?_
  refine SepWP.exists_elim fun z728 => ?_
  refine SepWP.exists_elim fun z720 => ?_
  refine SepWP.exists_elim fun z712 => ?_
  refine SepWP.exists_elim fun z704 => ?_
  refine SepWP.exists_elim fun z696 => ?_
  refine SepWP.exists_elim fun z688 => ?_
  wp_sym_steps 6
  refine Mgf.pf (by sep_focus) (call_memset hms _ (s.sp + 752#64) 0#8 192 (by decide) _ 0x215acc#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro a ap ar aa xas ca _
  have asp : a.sp = s.sp := by simp only [wp_norm, xas]
  refine Harness.Sha2.Sched.pre_eq ?_ (digestWords a b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 z688 z696 z704 z712 z720 z728 z732 z736 z740 z744 z748
    (((s.sp + 752#64) ↦ₛ List.replicate 192 0#8) ∗ F) target post ap ar aa ?_ ?_)
  · rw [asp];frame_perm
  · simp only [wp_norm,ca.2.1,asp]
  intro t tp tr ta ts t20 t8 kt w688 w696 w704 w712 h688 h696 h704 h712
  rw [asp] at t20 ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts t20 t8 ?_)
  · rw [words,dArray,h688, h696, h704, h712];try frame_perm
  refine ⟨fun r h => ?_,trivial,?_⟩
  · rw [kt.1 _ h]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [wp_norm,ca.2.2.2.1]
    · simp only [wp_norm,ca.2.2.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm,ca.2.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm,ca.2.2.2.2.2.2.1]
    · simp only [wp_norm,ca.2.2.2.2.2.2.2.1]
    · simp only [wp_norm,ca.2.2.2.2.1]
    · simp only [wp_norm,ca.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm,ca.2.2.2.2.2.1]
    · simp only [wp_norm,ca.2.2.1]
  · simp only [wp_norm,kt.2.2,ca.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.PrfMsg16
