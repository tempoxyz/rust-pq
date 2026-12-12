import Harness.Sha2.Chain24Middle
import Harness.Sha2.Chain16P3
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.Chain16

theorem p3_xsecond (a b : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (rv a) >>> 16) |||
      BitVec.setWidth 32 (BitVec.setWidth 64 (rv b) &&& 281470681808895#64) <<< 16) =
      BitVec.setWidth 64 (b.extractLsb' 16 8 ++ b.extractLsb' 24 8 ++ a.extractLsb' 0 8 ++ a.extractLsb' 8 8) := by
  simp only [rv, rev32_64]; bv_lanes

theorem p3_xthird (a b : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (rv a) >>> 16) |||
      BitVec.zeroExtend 32 (BitVec.extractLsb' 0 16 (rv b)) <<< 16) =
      BitVec.setWidth 64 (b.extractLsb' 16 8 ++ b.extractLsb' 24 8 ++ a.extractLsb' 0 8 ++ a.extractLsb' 8 8) := by
  simp only [rv, rev32_64]; bv_lanes

theorem spillMid (a b : BitVec 32) :
    (BitVec.zeroExtend 32 (BitVec.extractLsb' 16 16 (rv a)) |||
      BitVec.zeroExtend 32 (BitVec.extractLsb' 0 16 (rv b)) <<< 16) =
      b.extractLsb' 16 8 ++ b.extractLsb' 24 8 ++ a.extractLsb' 0 8 ++ a.extractLsb' 8 8 := by
  simp only [rv, rev32_64]; bv_lanes

theorem spillLast (a b : BitVec 32) :
    (BitVec.zeroExtend 32 (BitVec.extractLsb' 16 16 (rv a)) |||
      BitVec.setWidth 32 (BitVec.setWidth 64 (rv b) &&& 281470681808895#64) <<< 16) =
      b.extractLsb' 16 8 ++ b.extractLsb' 24 8 ++ a.extractLsb' 0 8 ++ a.extractLsb' 8 8 := by
  simp only [rv, rev32_64]; bv_lanes

set_option maxHeartbeats 12000000 in
/-- Fold the requested words into the chaining value, repack it across register
and stack boundaries and take the actual loop branch. -/
theorem p3 (s : State) (A0 A1 A2 A3 A4 A5 w0 w1 w2 w3 w4 w5 tw ew v x156 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21ffe4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h16 : s.readReg64 (.gpr 16#5) = BitVec.setWidth 64 A0)
    (h15 : s.readReg64 (.gpr 15#5) = BitVec.setWidth 64 A1)
    (h9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 A2)
    (h10 : s.readReg64 (.gpr 10#5) = BitVec.setWidth 64 A3)
    (h18 : s.readReg64 (.gpr 18#5) = BitVec.setWidth 64 A4)
    (h8 : s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 A5)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 w0)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 w1)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 w2)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 w3)
    (h5 : s.readReg64 (.gpr 5#5) = BitVec.setWidth 64 w4)
    (h30 : s.readReg64 (.gpr 30#5) = BitVec.setWidth 64 w5)
    (next : ∀ sf : State, sf.pc = (if tw + 1#32 = ew then 0x220084#64 else 0x21fe38#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (tw + 1#32) →
      sf.readReg64 (.gpr 26#5) = BitVec.setWidth 64 ((A0 + w0).extractLsb' 0 8 ++ (A0 + w0).extractLsb' 8 8 ++ (A0 + w0).extractLsb' 16 8 ++ (A0 + w0).extractLsb' 24 8) →
      sf.readReg64 (.gpr 21#5) = BitVec.setWidth 64 ((A1 + w1).extractLsb' 16 8 ++ (A1 + w1).extractLsb' 24 8 ++ (A0 + w0).extractLsb' 0 8 ++ (A0 + w0).extractLsb' 8 8) →
      sf.readReg64 (.gpr 22#5) = BitVec.setWidth 64 ((A2 + w2).extractLsb' 16 8 ++ (A2 + w2).extractLsb' 24 8 ++ (A1 + w1).extractLsb' 0 8 ++ (A1 + w1).extractLsb' 8 8) →
      sf.readReg64 (.gpr 4#5) = BitVec.setWidth 64 ((A4 + w4).extractLsb' 16 8 ++ (A4 + w4).extractLsb' 24 8 ++ (A3 + w3).extractLsb' 0 8 ++ (A3 + w3).extractLsb' 8 8) →
      sf.readReg64 (.gpr 0#5) = BitVec.setWidth 64 ((A5 + w5).extractLsb' 16 8 ++ (A5 + w5).extractLsb' 24 8 ++ (A4 + w4).extractLsb' 0 8 ++ (A4 + w4).extractLsb' 8 8) →
      sf.readReg64 (.gpr 17#5) = BitVec.setWidth 64 (v.extractLsb' 16 16 ++ (A5 + w5).extractLsb' 0 8 ++ (A5 + w5).extractLsb' 8 8) →
      KeepRegs [20#5, 23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp + 448#64) 256 ∗ ((s.sp + 148#64) ↦₃₂ tw) ∗
       ((s.sp + 152#64) ↦₃₂ v) ∗
       ((s.sp + 140#64) ↦₃₂ ew) ∗
       ((s.sp + 156#64) ↦₃₂ ((A3 + w3).extractLsb' 16 8 ++ (A3 + w3).extractLsb' 24 8 ++ (A2 + w2).extractLsb' 0 8 ++ (A2 + w2).extractLsb' 8 8)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 448#64) 256 ∗ ((s.sp + 148#64) ↦₃₂ tw) ∗
       ((s.sp + 152#64) ↦₃₂ v) ∗
       ((s.sp + 140#64) ↦₃₂ ew) ∗
       ((s.sp + 156#64) ↦₃₂ x156) ∗ F) post := by
  have hcode := chain_hasCode
  rw [memRegion_split' (b := s.sp + 448#64) (N := 256) (n := 4) (k := 252) (b' := s.sp + 452#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 452#64) (N := 252) (n := 4) (k := 248) (b' := s.sp + 456#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 456#64) (N := 248) (n := 4) (k := 244) (b' := s.sp + 460#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 460#64) (N := 244) (n := 4) (k := 240) (b' := s.sp + 464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 464#64) (N := 240) (n := 4) (k := 236) (b' := s.sp + 468#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 468#64) (N := 236) (n := 4) (k := 232) (b' := s.sp + 472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun u5 => ?_
  refine SepWP.exists_elim fun u4 => ?_
  refine SepWP.exists_elim fun u3 => ?_
  refine SepWP.exists_elim fun u2 => ?_
  refine SepWP.exists_elim fun u1 => ?_
  refine SepWP.exists_elim fun u0 => ?_
  wp_sym_steps 16
  rw [pointsTo32_split16 (s.sp + 456#64), show s.sp + 456#64 + 2#64 = s.sp + 458#64 from by bv_omega]
  wp_sym_steps 5
  rw [pointsTo32_split16 (s.sp + 460#64), show s.sp + 460#64 + 2#64 = s.sp + 462#64 from by bv_omega]
  wp_sym_steps 3
  rw [pointsTo32_split16 (s.sp + 464#64), show s.sp + 464#64 + 2#64 = s.sp + 466#64 from by bv_omega]
  wp_sym_steps 16
  rw [Chain16.split16_back (s.sp + 456#64) (s.sp + 458#64) _ (by bv_omega),
    Chain16.split16_back (s.sp + 460#64) (s.sp + 462#64) _ (by bv_omega),
    Chain16.split16_back (s.sp + 464#64) (s.sp + 466#64) _ (by bv_omega)]
  rw [spillMid (A2 + w2) (A3 + w3)]
  refine SepWP.weaken_pre ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [memRegion_split' (b := s.sp + 448#64) (N := 256) (n := 4) (k := 252) (b' := s.sp + 452#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 452#64) (N := 252) (n := 4) (k := 248) (b' := s.sp + 456#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 456#64) (N := 248) (n := 4) (k := 244) (b' := s.sp + 460#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 460#64) (N := 244) (n := 4) (k := 240) (b' := s.sp + 464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 464#64) (N := 240) (n := 4) (k := 236) (b' := s.sp + 468#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 468#64) (N := 236) (n := 4) (k := 232) (b' := s.sp + 472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 448#64) (rv (A0 + w0)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 452#64) (rv (A1 + w1)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 456#64) (rv (A2 + w2)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 460#64) (rv (A3 + w3)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 464#64) (rv (A4 + w4)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 468#64) (rv (A5 + w5)))
    exact Entails.of_eq (by frame_perm)
  · by_cases h : tw + 1#32 = ew <;> simp [wp_norm, h]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; exact p3_x28 _
  · simp only [wp_norm]; exact p3_xsecond _ _
  · simp only [wp_norm]; exact p3_xthird _ _
  · simp only [wp_norm]; exact p3_x29 _ _
  · simp only [wp_norm]; exact p3_x25 _ _
  · simp only [wp_norm]; exact p3_x6 _ _
  · refine ⟨fun i hi => ?_, ?_, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Chain24
