import Harness.Sha2.Chain32Middle
import Harness.Sha2.Chain16P3
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.Chain16

theorem p3_xsecond (a b : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (rv a) >>> 16) |||
      BitVec.setWidth 32 (BitVec.setWidth 64 (rv b) &&& 65535#64) <<< 16) =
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
theorem p3 (s : State) (A0 A1 A2 A3 A4 A5 A6 A7 w0 w1 w2 w3 w4 w5 w6 w7 tw ew v x696 x156 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226fa8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h16 : s.readReg64 (.gpr 16#5) = BitVec.setWidth 64 A0)
    (h15 : s.readReg64 (.gpr 15#5) = BitVec.setWidth 64 A1)
    (h11 : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 A2)
    (h12 : s.readReg64 (.gpr 12#5) = BitVec.setWidth 64 A3)
    (h18 : s.readReg64 (.gpr 18#5) = BitVec.setWidth 64 A4)
    (h10 : s.readReg64 (.gpr 10#5) = BitVec.setWidth 64 A5)
    (h8 : s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 A6)
    (h9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 A7)
    (h3 : s.readReg64 (.gpr 3#5) = BitVec.setWidth 64 w0)
    (h7 : s.readReg64 (.gpr 7#5) = BitVec.setWidth 64 w1)
    (h5 : s.readReg64 (.gpr 5#5) = BitVec.setWidth 64 w2)
    (h4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w3)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 w4)
    (h30 : s.readReg64 (.gpr 30#5) = BitVec.setWidth 64 w5)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 w6)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 w7)
    (next : ∀ sf : State, sf.pc = (if tw + 1#32 = ew then 0x227080#64 else 0x226de8#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (tw + 1#32) →
      sf.readReg64 (.gpr 28#5) = BitVec.setWidth 64 ((A0 + w0).extractLsb' 0 8 ++ (A0 + w0).extractLsb' 8 8 ++ (A0 + w0).extractLsb' 16 8 ++ (A0 + w0).extractLsb' 24 8) →
      sf.readReg64 (.gpr 19#5) = BitVec.setWidth 64 ((A1 + w1).extractLsb' 16 8 ++ (A1 + w1).extractLsb' 24 8 ++ (A0 + w0).extractLsb' 0 8 ++ (A0 + w0).extractLsb' 8 8) →
      sf.readReg64 (.gpr 25#5) = BitVec.setWidth 64 ((A2 + w2).extractLsb' 16 8 ++ (A2 + w2).extractLsb' 24 8 ++ (A1 + w1).extractLsb' 0 8 ++ (A1 + w1).extractLsb' 8 8) →
      sf.readReg64 (.gpr 26#5) = BitVec.setWidth 64 ((A3 + w3).extractLsb' 16 8 ++ (A3 + w3).extractLsb' 24 8 ++ (A2 + w2).extractLsb' 0 8 ++ (A2 + w2).extractLsb' 8 8) →
      sf.readReg64 (.gpr 29#5) = BitVec.setWidth 64 ((A4 + w4).extractLsb' 16 8 ++ (A4 + w4).extractLsb' 24 8 ++ (A3 + w3).extractLsb' 0 8 ++ (A3 + w3).extractLsb' 8 8) →
      sf.readReg64 (.gpr 20#5) = BitVec.setWidth 64 ((A5 + w5).extractLsb' 16 8 ++ (A5 + w5).extractLsb' 24 8 ++ (A4 + w4).extractLsb' 0 8 ++ (A4 + w4).extractLsb' 8 8) →
      sf.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (v.extractLsb' 16 16 ++ (A7 + w7).extractLsb' 0 8 ++ (A7 + w7).extractLsb' 8 8) →
      KeepRegsV [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp + 432#64) 256 ∗ ((s.sp + 700#64) ↦₃₂ tw) ∗
       ((s.sp + 152#64) ↦₃₂ v) ∗
       ((s.sp + 144#64) ↦₃₂ ew) ∗
       ((s.sp + 696#64) ↦₃₂ ((A6 + w6).extractLsb' 16 8 ++ (A6 + w6).extractLsb' 24 8 ++ (A5 + w5).extractLsb' 0 8 ++ (A5 + w5).extractLsb' 8 8)) ∗
       ((s.sp + 156#64) ↦₃₂ ((A7 + w7).extractLsb' 16 8 ++ (A7 + w7).extractLsb' 24 8 ++ (A6 + w6).extractLsb' 0 8 ++ (A6 + w6).extractLsb' 8 8)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 432#64) 256 ∗ ((s.sp + 700#64) ↦₃₂ tw) ∗
       ((s.sp + 152#64) ↦₃₂ v) ∗
       ((s.sp + 144#64) ↦₃₂ ew) ∗
       ((s.sp + 696#64) ↦₃₂ x696) ∗
       ((s.sp + 156#64) ↦₃₂ x156) ∗ F) post := by
  have hcode := chain_hasCode
  rw [memRegion_split' (b := s.sp + 432#64) (N := 256) (n := 4) (k := 252) (b' := s.sp + 436#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 436#64) (N := 252) (n := 4) (k := 248) (b' := s.sp + 440#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 440#64) (N := 248) (n := 4) (k := 244) (b' := s.sp + 444#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 444#64) (N := 244) (n := 4) (k := 240) (b' := s.sp + 448#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 448#64) (N := 240) (n := 4) (k := 236) (b' := s.sp + 452#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 452#64) (N := 236) (n := 4) (k := 232) (b' := s.sp + 456#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 456#64) (N := 232) (n := 4) (k := 228) (b' := s.sp + 460#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 460#64) (N := 228) (n := 4) (k := 224) (b' := s.sp + 464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun u7 => ?_
  refine SepWP.exists_elim fun u6 => ?_
  refine SepWP.exists_elim fun u5 => ?_
  refine SepWP.exists_elim fun u4 => ?_
  refine SepWP.exists_elim fun u3 => ?_
  refine SepWP.exists_elim fun u2 => ?_
  refine SepWP.exists_elim fun u1 => ?_
  refine SepWP.exists_elim fun u0 => ?_
  wp_sym_steps 19
  rw [pointsTo32_split16 (s.sp + 440#64), show s.sp + 440#64 + 2#64 = s.sp + 442#64 from by bv_omega]
  wp_sym_steps 4
  rw [pointsTo32_split16 (s.sp + 444#64), show s.sp + 444#64 + 2#64 = s.sp + 446#64 from by bv_omega]
  wp_sym_steps 4
  rw [pointsTo32_split16 (s.sp + 448#64), show s.sp + 448#64 + 2#64 = s.sp + 450#64 from by bv_omega]
  wp_sym_steps 5
  rw [pointsTo32_split16 (s.sp + 452#64), show s.sp + 452#64 + 2#64 = s.sp + 454#64 from by bv_omega]
  wp_sym_steps 2
  rw [pointsTo32_split16 (s.sp + 456#64), show s.sp + 456#64 + 2#64 = s.sp + 458#64 from by bv_omega]
  wp_sym_steps 20
  rw [Chain16.split16_back (s.sp + 440#64) (s.sp + 442#64) _ (by bv_omega),
    Chain16.split16_back (s.sp + 444#64) (s.sp + 446#64) _ (by bv_omega),
    Chain16.split16_back (s.sp + 448#64) (s.sp + 450#64) _ (by bv_omega),
    Chain16.split16_back (s.sp + 452#64) (s.sp + 454#64) _ (by bv_omega),
    Chain16.split16_back (s.sp + 456#64) (s.sp + 458#64) _ (by bv_omega)]
  rw [spillMid (A5 + w5) (A6 + w6), spillLast (A6 + w6) (A7 + w7)]
  refine SepWP.weaken_pre ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [memRegion_split' (b := s.sp + 432#64) (N := 256) (n := 4) (k := 252) (b' := s.sp + 436#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 436#64) (N := 252) (n := 4) (k := 248) (b' := s.sp + 440#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 440#64) (N := 248) (n := 4) (k := 244) (b' := s.sp + 444#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 444#64) (N := 244) (n := 4) (k := 240) (b' := s.sp + 448#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 448#64) (N := 240) (n := 4) (k := 236) (b' := s.sp + 452#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 452#64) (N := 236) (n := 4) (k := 232) (b' := s.sp + 456#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 456#64) (N := 232) (n := 4) (k := 228) (b' := s.sp + 460#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 460#64) (N := 228) (n := 4) (k := 224) (b' := s.sp + 464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 432#64) (rv (A0 + w0)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 436#64) (rv (A1 + w1)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 440#64) (rv (A2 + w2)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 444#64) (rv (A3 + w3)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 448#64) (rv (A4 + w4)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 452#64) (rv (A5 + w5)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 456#64) (rv (A6 + w6)))
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo32_entails_memRegion (s.sp + 460#64) (rv (A7 + w7)))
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
  · simp only [wp_norm]; exact p3_x29 _ _
  · simp only [wp_norm]; exact p3_x29 _ _
  · simp only [wp_norm]; exact p3_x6 _ _
  · refine ⟨fun i hi => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Chain32
