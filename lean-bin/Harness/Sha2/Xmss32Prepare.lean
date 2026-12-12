import Harness.Sha2.Xmss32PrepA
import Harness.Sha2.Xmss32PrepB
import Harness.Sha2.Xmss32PrepC
import Harness.Sha2.Xmss32PrepD
import Harness.Sha2.ThashVals16Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs
arm64_proof_prelude

/-- Reassemble the stores of the address and padding as the FIPS 205 byte strings. -/
theorem pair_fields (s : State) (layer : BitVec 32) (tree : BitVec 64) (h i : BitVec 32) :
    (((s.sp + 32#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 118#64) ↦₈ 0x80#8) ∗
       ((s.sp + 158#64) ↦₁₆ 0xb006#16) ∗
       Tables) =
       ((s.sp + 118#64) ↦₈ (0x80#8)) ∗
       ((s.sp + 32#64) ↦₈ (layer.extractLsb' 0 8)) ∗
       ((s.sp + 41#64) ↦₈ (2#8)) ∗
       ((s.sp + 42#64) ↦₁₆ (0#16)) ∗
       ((s.sp + 44#64) ↦₁₆ (0#16)) ∗
       Tables ∗
       ((s.sp + 33#64) ↦₈ (tree.extractLsb' 56 8)) ∗
       ((s.sp + 37#64) ↦₈ (tree.extractLsb' 24 8)) ∗
       ((s.sp + 34#64) ↦₈ (tree.extractLsb' 48 8)) ∗
       ((s.sp + 35#64) ↦₈ (tree.extractLsb' 40 8)) ∗
       ((s.sp + 36#64) ↦₈ (tree.extractLsb' 32 8)) ∗
       ((s.sp + 38#64) ↦₈ (tree.extractLsb' 16 8)) ∗
       ((s.sp + 39#64) ↦₈ (tree.extractLsb' 8 8)) ∗
       ((s.sp + 40#64) ↦₈ (tree.extractLsb' 0 8)) ∗
       ((s.sp + 46#64) ↦₁₆ (h.extractLsb' 16 8 ++ h.extractLsb' 24 8)) ∗
       ((s.sp + 48#64) ↦₁₆ (h.extractLsb' 0 8 ++ h.extractLsb' 8 8)) ∗
       ((s.sp + 50#64) ↦₁₆ (i.extractLsb' 16 8 ++ i.extractLsb' 24 8)) ∗
       ((s.sp + 52#64) ↦₁₆ (i.extractLsb' 0 8 ++ i.extractLsb' 8 8)) ∗
       ((s.sp + 158#64) ↦₁₆ 0xb006#16) := by
  have e : adc layer tree 2#32 0#32 h i = _ := ThashVals16.adc_eq layer tree 2#32 0#32 h i
  rw [e]
  simp only [pointsTo16_split8,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,
    BitVec.reduceAdd,BitVec.reduceExtractLsb',BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right]
  ac_rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem prepare (s : State) (seed : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (h i : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227154#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = seed)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 layer)
    (x23 : s.readReg64 (.gpr 23#5) = tree)
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 32#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 h)
    (next : ∀ sf : State, sf.pc = 0x220dcc#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 .lr = 0x227268#64 →
      sf.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      sf.readReg64 (.gpr 1#5) = seed →
      sf.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      sf.readReg64 (.gpr 3#5) = 128#64 →
      sf.readReg64 (.gpr 4#5) = 0#64 → KeepRegs [19#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        ((((s.sp + 32#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 118#64) ↦₈ 0x80#8) ∗
       ((s.sp + 158#64) ↦₁₆ 0xb006#16) ∗
       Tables) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 22 ∗
       memRegion (s.sp + 118#64) 1 ∗
       memRegion (s.sp + 158#64) 2 ∗
       Tables ∗ F) post := by
  rw [memRegion_split' (b := s.sp + 32#64) (N := 22) (n := 1) (k := 21) (b' := s.sp + 33#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 33#64) (N := 21) (n := 1) (k := 20) (b' := s.sp + 34#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 34#64) (N := 20) (n := 1) (k := 19) (b' := s.sp + 35#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 35#64) (N := 19) (n := 1) (k := 18) (b' := s.sp + 36#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 36#64) (N := 18) (n := 1) (k := 17) (b' := s.sp + 37#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 37#64) (N := 17) (n := 1) (k := 16) (b' := s.sp + 38#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 38#64) (N := 16) (n := 1) (k := 15) (b' := s.sp + 39#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 39#64) (N := 15) (n := 1) (k := 14) (b' := s.sp + 40#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 40#64) (N := 14) (n := 1) (k := 13) (b' := s.sp + 41#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 41#64) (N := 13) (n := 1) (k := 12) (b' := s.sp + 42#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 42#64) (N := 12) (n := 2) (k := 10) (b' := s.sp + 44#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 44#64) (N := 10) (n := 2) (k := 8) (b' := s.sp + 46#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 46#64) (N := 8) (n := 2) (k := 6) (b' := s.sp + 48#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 48#64) (N := 6) (n := 2) (k := 4) (b' := s.sp + 50#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 50#64) (N := 4) (n := 2) (k := 2) (b' := s.sp + 52#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_one, memRegion_two, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun zz => ?_
  refine SepWP.exists_elim fun old => ?_
  refine SepWP.exists_elim fun p20 => ?_
  refine SepWP.exists_elim fun p18 => ?_
  refine SepWP.exists_elim fun p16 => ?_
  refine SepWP.exists_elim fun p14 => ?_
  refine SepWP.exists_elim fun p12 => ?_
  refine SepWP.exists_elim fun p10 => ?_
  refine SepWP.exists_elim fun p9 => ?_
  refine SepWP.exists_elim fun p8 => ?_
  refine SepWP.exists_elim fun p7 => ?_
  refine SepWP.exists_elim fun p6 => ?_
  refine SepWP.exists_elim fun p5 => ?_
  refine SepWP.exists_elim fun p4 => ?_
  refine SepWP.exists_elim fun p3 => ?_
  refine SepWP.exists_elim fun p2 => ?_
  refine SepWP.exists_elim fun p1 => ?_
  refine SepWP.exists_elim fun p0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (prepA s tree
    (((s.sp + 118#64) ↦₈ (old)) ∗
       ((s.sp + 32#64) ↦₈ (p0)) ∗
       ((s.sp + 41#64) ↦₈ (p9)) ∗
       ((s.sp + 42#64) ↦₁₆ (p10)) ∗
       ((s.sp + 44#64) ↦₁₆ (p12)) ∗

       ((s.sp + 33#64) ↦₈ (p1)) ∗
       ((s.sp + 37#64) ↦₈ (p5)) ∗
       ((s.sp + 34#64) ↦₈ (p2)) ∗
       ((s.sp + 35#64) ↦₈ (p3)) ∗
       ((s.sp + 36#64) ↦₈ (p4)) ∗
       ((s.sp + 38#64) ↦₈ (p6)) ∗
       ((s.sp + 39#64) ↦₈ (p7)) ∗
       ((s.sp + 40#64) ↦₈ (p8)) ∗
       ((s.sp + 46#64) ↦₁₆ (p14)) ∗
       ((s.sp + 48#64) ↦₁₆ (p16)) ∗
       ((s.sp + 50#64) ↦₁₆ (p18)) ∗
       ((s.sp + 52#64) ↦₁₆ (p20)) ∗
       ((s.sp + 158#64) ↦₁₆ (zz)) ∗ F) _ _ hpc hrun hal x23 x24 ?_)
  · frame_perm
  intro a pa ra aa sa a0 a1 a2 a3 a8 a9 a10 ka
  refine Harness.Sha2.Sched.pre_eq ?_ (prepB a (rev64 tree) layer h i old p0 p9 p10 p12
    (((s.sp + 33#64) ↦₈ (p1)) ∗
       ((s.sp + 37#64) ↦₈ (p5)) ∗ ((s.sp + 34#64) ↦₈ (p2)) ∗
       ((s.sp + 35#64) ↦₈ (p3)) ∗
       ((s.sp + 36#64) ↦₈ (p4)) ∗
       ((s.sp + 38#64) ↦₈ (p6)) ∗
       ((s.sp + 39#64) ↦₈ (p7)) ∗
       ((s.sp + 40#64) ↦₈ (p8)) ∗
       ((s.sp + 46#64) ↦₁₆ (p14)) ∗
       ((s.sp + 48#64) ↦₁₆ (p16)) ∗
       ((s.sp + 50#64) ↦₁₆ (p18)) ∗
       ((s.sp + 52#64) ↦₁₆ (p20)) ∗
       ((s.sp + 158#64) ↦₁₆ (zz)) ∗ F) _ _ pa ra aa a8 a9
    ((ka.1 _ (by decide)).trans x21) ((ka.1 _ (by decide)).trans x25)
    ((ka.1 _ (by decide)).trans x26) a0 a1 a2 a3 ?_)
  · rw [sa]; frame_perm
  intro b pb rb ab sb b0 b1 b2 b3 c0 c1 c2 c3 c4 c10 kb
  refine Harness.Sha2.Sched.pre_eq ?_ (prepC b tree h i p1 p5
    (((s.sp + 118#64) ↦₈ (0x80#8)) ∗
       ((s.sp + 32#64) ↦₈ (layer.extractLsb' 0 8)) ∗
       ((s.sp + 41#64) ↦₈ (2#8)) ∗
       ((s.sp + 42#64) ↦₁₆ (0#16)) ∗
       ((s.sp + 44#64) ↦₁₆ (0#16)) ∗
       Tables ∗ ((s.sp + 34#64) ↦₈ (p2)) ∗
       ((s.sp + 35#64) ↦₈ (p3)) ∗
       ((s.sp + 36#64) ↦₈ (p4)) ∗
       ((s.sp + 38#64) ↦₈ (p6)) ∗
       ((s.sp + 39#64) ↦₈ (p7)) ∗
       ((s.sp + 40#64) ↦₈ (p8)) ∗
       ((s.sp + 46#64) ↦₁₆ (p14)) ∗
       ((s.sp + 48#64) ↦₁₆ (p16)) ∗
       ((s.sp + 50#64) ↦₁₆ (p18)) ∗
       ((s.sp + 52#64) ↦₁₆ (p20)) ∗
       ((s.sp + 158#64) ↦₁₆ (zz)) ∗ F) _ _ pb rb ab (by rw [c10,a10,sb,sa]) b0 b1 b2 b3 ?_)
  · rw [sb,sa]; frame_perm
  rintro c _ _ rfl rfl pc rc ac sc d0 d8 d9 d10 d11 d12 g0 g1 g2 g3 g4 kc
  refine Harness.Sha2.Sched.pre_eq ?_ (prepD c tree h i p2 p3 p4 p6 p7 p8 p14 p16 p18 p20 zz
    (((s.sp + 118#64) ↦₈ (0x80#8)) ∗
       ((s.sp + 32#64) ↦₈ (layer.extractLsb' 0 8)) ∗
       ((s.sp + 41#64) ↦₈ (2#8)) ∗
       ((s.sp + 42#64) ↦₁₆ (0#16)) ∗
       ((s.sp + 44#64) ↦₁₆ (0#16)) ∗
       Tables ∗ ((s.sp + 33#64) ↦₈ (tree.extractLsb' 56 8)) ∗
       ((s.sp + 37#64) ↦₈ (tree.extractLsb' 24 8)) ∗ F) _ _ pc rc ac d8 d9 (by rw [d10,sc]) d11 d12 d0 ?_)
  · rw [sc,sb,sa]; frame_perm
  rintro d _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    pd rd ad' sd lr t0 t1 t2 t3 t4 kd
  refine Harness.Sha2.Sched.pre_eq ?_ (next d pd rd ad' (sd.trans (sc.trans (sb.trans sa))) lr
    (by rw [t0,g0,c0,sa]) (by rw [t1,g1,c1,ka.1 _ (by decide),x20])
    (by rw [t2,g2,c2,sa]) (by rw [t3,g3,c3]) (by rw [t4,g4,c4])
    ((KeepRegs.mono (by decide) ka).trans (kb.trans (kc.trans kd))))
  rw [pair_fields,sc,sb,sa]
  frame_perm

end Harness.Sha2.Xmss32
