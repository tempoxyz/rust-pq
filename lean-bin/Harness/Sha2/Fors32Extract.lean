import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Frame
import Harness.Sha2.ThashVals32Base
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Vec2
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32 Harness.Sha2.C512
arm64_proof_prelude

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 32000 in
/-- The vector and scalar byte reversals write the first 32 digest bytes. -/
theorem extract (s0 s : State) (out t0 t1 t2 t3 t4 t5 t6 t7 y0 y1 y2 y3 o0 o1 o2 o3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x224c7c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hout : s.readReg64 (.gpr 22#5) = out) (hk : KeepRegs [27#5, 28#5] s0 s)
    (next : ∀ (sf : State) (v0 v1 v2 v3 : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8),
      d0 = t0.extractLsb' 56 8 →
      d1 = t0.extractLsb' 48 8 →
      d2 = t0.extractLsb' 40 8 →
      d3 = t0.extractLsb' 32 8 →
      d4 = t0.extractLsb' 24 8 →
      d5 = t0.extractLsb' 16 8 →
      d6 = t0.extractLsb' 8 8 →
      d7 = t0.extractLsb' 0 8 →
      d8 = t1.extractLsb' 56 8 →
      d9 = t1.extractLsb' 48 8 →
      d10 = t1.extractLsb' 40 8 →
      d11 = t1.extractLsb' 32 8 →
      d12 = t1.extractLsb' 24 8 →
      d13 = t1.extractLsb' 16 8 →
      d14 = t1.extractLsb' 8 8 →
      d15 = t1.extractLsb' 0 8 →
      d16 = t2.extractLsb' 56 8 →
      d17 = t2.extractLsb' 48 8 →
      d18 = t2.extractLsb' 40 8 →
      d19 = t2.extractLsb' 32 8 →
      d20 = t2.extractLsb' 24 8 →
      d21 = t2.extractLsb' 16 8 →
      d22 = t2.extractLsb' 8 8 →
      d23 = t2.extractLsb' 0 8 →
      d24 = t3.extractLsb' 56 8 →
      d25 = t3.extractLsb' 48 8 →
      d26 = t3.extractLsb' 40 8 →
      d27 = t3.extractLsb' 32 8 →
      d28 = t3.extractLsb' 24 8 →
      d29 = t3.extractLsb' 16 8 →
      d30 = t3.extractLsb' 8 8 →
      d31 = t3.extractLsb' 0 8 →
      sf.pc = 0x224db8#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → (sf.readReg64 .lr = s0.readReg64 .lr ∧ CalleeSavedPreserved s0 sf) →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 160#64) ↦₆₄ t0) ∗
       ((s.sp + 168#64) ↦₆₄ t1) ∗
       ((s.sp + 176#64) ↦₆₄ t2) ∗
       ((s.sp + 184#64) ↦₆₄ t3) ∗
       ((s.sp + 192#64) ↦₆₄ t4) ∗
       ((s.sp + 200#64) ↦₆₄ t5) ∗
       ((s.sp + 208#64) ↦₆₄ t6) ∗
       ((s.sp + 216#64) ↦₆₄ t7) ∗
         (s.sp ↦₆₄ v0) ∗
       ((s.sp + 8#64) ↦₆₄ v1) ∗
       ((s.sp + 16#64) ↦₆₄ v2) ∗
       ((s.sp + 24#64) ↦₆₄ v3) ∗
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
       ((out + 15#64) ↦₈ d15) ∗
       ((out + 16#64) ↦₈ d16) ∗
       ((out + 17#64) ↦₈ d17) ∗
       ((out + 18#64) ↦₈ d18) ∗
       ((out + 19#64) ↦₈ d19) ∗
       ((out + 20#64) ↦₈ d20) ∗
       ((out + 21#64) ↦₈ d21) ∗
       ((out + 22#64) ↦₈ d22) ∗
       ((out + 23#64) ↦₈ d23) ∗
       ((out + 24#64) ↦₈ d24) ∗
       ((out + 25#64) ↦₈ d25) ∗
       ((out + 26#64) ↦₈ d26) ∗
       ((out + 27#64) ↦₈ d27) ∗
       ((out + 28#64) ↦₈ d28) ∗
       ((out + 29#64) ↦₈ d29) ∗
       ((out + 30#64) ↦₈ d30) ∗
       ((out + 31#64) ↦₈ d31) ∗ Saved s.sp s0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 160#64) ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗
       (s.sp ↦₆₄ y0) ∗
       ((s.sp + 8#64) ↦₆₄ y1) ∗
       ((s.sp + 16#64) ↦₆₄ y2) ∗
       ((s.sp + 24#64) ↦₆₄ y3) ∗
       (out ↦₆₄ o0) ∗
       ((out + 8#64) ↦₆₄ o1) ∗
       ((out + 16#64) ↦₆₄ o2) ∗
       ((out + 24#64) ↦₆₄ o3) ∗ Saved s.sp s0 ∗ F) post := by
  have hcode := fors32_hasCode
  rw [st8, Harness.Shake.Thash32.tword out o0,
    Harness.Shake.Thash32.tword (out + 8#64) o1,
    Harness.Shake.Thash32.tword (out + 16#64) o2,
    Harness.Shake.Thash32.tword (out + 24#64) o3]
  simp only [Saved,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 79
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
    (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [wp_norm]
      all_goals first | rfl | exact hk.2.2 | exact hk.2.1 | exact hk.1 _ (by decide))
  all_goals try fin_byte


set_option maxHeartbeats 8000000 in
theorem finish (s0 s : State) (out : BitVec 64) (st : List (BitVec 64)) (hs : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x224c7c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hout : s.readReg64 (.gpr 22#5) = out) (hk : KeepRegs [27#5, 28#5] s0 s)
    (next : ∀ sf : State, sf.pc = 0x224db8#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → (sf.readReg64 .lr = s0.readReg64 .lr ∧ CalleeSavedPreserved s0 sf) →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ (SF.digest st).take 32) ∗ memRegion s.sp 32 ∗ memRegion (s.sp + 160#64) 64 ∗ Saved s.sp s0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 160#64) ↦ₛ enc64 st) ∗ memRegion s.sp 32 ∗ memRegion out 32 ∗ Saved s.sp s0 ∗ F) post := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7,rfl⟩ : ∃ t0 t1 t2 t3 t4 t5 t6 t7, st = [t0, t1, t2, t3, t4, t5, t6, t7] :=
    match st,hs with
    | [t0, t1, t2, t3, t4, t5, t6, t7], _ => ⟨t0, t1, t2, t3, t4, t5, t6, t7,rfl⟩
  rw [memRegion_split' (b := s.sp) (N := 32) (n := 8) (k := 24) (b' := s.sp + 8#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 8#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 16#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 16#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out) (N := 32) (n := 8) (k := 24) (b' := out + 8#64) rfl rfl (by decide),
    memRegion_split' (b := out + 8#64) (N := 24) (n := 8) (k := 16) (b' := out + 16#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out + 16#64) (N := 16) (n := 8) (k := 8) (b' := out + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o3 => ?_
  refine SepWP.exists_elim fun o2 => ?_
  refine SepWP.exists_elim fun o1 => ?_
  refine SepWP.exists_elim fun o0 => ?_
  refine SepWP.exists_elim fun y3 => ?_
  refine SepWP.exists_elim fun y2 => ?_
  refine SepWP.exists_elim fun y1 => ?_
  refine SepWP.exists_elim fun y0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (extract s0 s out t0 t1 t2 t3 t4 t5 t6 t7 y0 y1 y2 y3 o0 o1 o2 o3
    F _ _ hpc hrun hal hout hk ?_)
  · frame_perm
  intro sf v0 v1 v2 v3 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23 hd24 hd25 hd26 hd27 hd28 hd29 hd30 hd31 pc run al sp vec
  subst hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23 hd24 hd25 hd26 hd27 hd28 hd29 hd30 hd31
  refine SepWP.weaken_pre ?_ (next sf pc run al sp vec)
  rw [SF.digest8, memRegion_split' (b := s.sp) (N := 32) (n := 8) (k := 24) (b' := s.sp + 8#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 8#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 16#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 16#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide), memRegion_split' (b := s.sp + 160#64) (N := 64) (n := 8) (k := 56) (b' := s.sp + 168#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 168#64) (N := 56) (n := 8) (k := 48) (b' := s.sp + 176#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 176#64) (N := 48) (n := 8) (k := 40) (b' := s.sp + 184#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 184#64) (N := 40) (n := 8) (k := 32) (b' := s.sp + 192#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 192#64) (N := 32) (n := 8) (k := 24) (b' := s.sp + 200#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 200#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 208#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 208#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 216#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [List.take_succ_cons,List.take_zero,pointsToBytes_cons,pointsToBytes_nil,
    sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion s.sp v0)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 8#64) v1)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 16#64) v2)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 24#64) v3)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 160#64) t0)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 168#64) t1)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 176#64) t2)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 184#64) t3)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 192#64) t4)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 200#64) t5)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 208#64) t6)
  sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 216#64) t7)
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fors32
