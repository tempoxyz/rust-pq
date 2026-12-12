import Harness.Sha2.Chain32Prime
import Harness.Sha2.Chain32P3
import Harness.Sha2.Chain32Iter
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude

/-- The high half of the first register is dead. Two bytes beyond
the value, at the other end, are live and must survive every hash. -/
def Qregs (s : State) (c54 c55 : BitVec 8) (q : List (BitVec 8)) : Prop :=
  ∃ h16 : BitVec 16,
    s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ q[1]! ++ q[0]!) ∧
    s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (q[5]! ++ q[4]! ++ q[3]! ++ q[2]!) ∧
    s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (q[9]! ++ q[8]! ++ q[7]! ++ q[6]!) ∧
    s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (q[13]! ++ q[12]! ++ q[11]! ++ q[10]!) ∧
    s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (q[17]! ++ q[16]! ++ q[15]! ++ q[14]!) ∧
    s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (q[21]! ++ q[20]! ++ q[19]! ++ q[18]!) ∧
    s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (c55 ++ c54 ++ q[31]! ++ q[30]!)

def IMem (a : BitVec 64) (W0 W1 W2 W3 _W14 _W15 : BitVec 32) (c16 c17 : BitVec 8)
    (w0 w1 w2 w3 w4 w5 w6 w7 ew u104 u140 u148 u152 u700 : BitVec 32) (q : List (BitVec 8)) : SepProp :=
  memRegion (a + 176#64) 256 ∗ memRegion (a + 432#64) 256 ∗ KTab ∗
       ((a + 72#64) ↦₃₂ w1) ∗
       ((a + 76#64) ↦₃₂ w2) ∗
       ((a + 80#64) ↦₃₂ w3) ∗
       ((a + 84#64) ↦₃₂ w5) ∗
       ((a + 88#64) ↦₃₂ w6) ∗
       ((a + 92#64) ↦₃₂ w7) ∗
       ((a + 96#64) ↦₃₂ w0) ∗
       ((a + 100#64) ↦₃₂ w4) ∗ ((a + 144#64) ↦₃₂ ew) ∗
       ((a + 108#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((a + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((a + 120#64) ↦₆₄ (W3 ++ W2)) ∗ ((a + 696#64) ↦₃₂ (q[25]! ++ q[24]! ++ q[23]! ++ q[22]!)) ∗
       ((a + 156#64) ↦₃₂ (q[29]! ++ q[28]! ++ q[27]! ++ q[26]!)) ∗ ((a + 104#64) ↦₃₂ u104) ∗
       ((a + 140#64) ↦₃₂ u140) ∗
       ((a + 148#64) ↦₃₂ u148) ∗
       ((a + 152#64) ↦₃₂ u152) ∗
       ((a + 700#64) ↦₃₂ u700)

set_option maxHeartbeats 16000000 in
theorem istep (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (W0 W1 W2 W3 W14 W15 : BitVec 32) (c16 c17 c54 c55 : BitVec 8)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 : BitVec 8) (t : BitVec 32) (B : List (BitVec 8))
    (hB : Spec.SHA256.blockWords B = [W0, W1, W2, W3, (c16 ++ c17 ++ (t.extractLsb' 24 8) ++ (t.extractLsb' 16 8)), ((t.extractLsb' 8 8) ++ (t.extractLsb' 0 8) ++ q0 ++ q1), (q2 ++ q3 ++ q4 ++ q5), (q6 ++ q7 ++ q8 ++ q9), (q10 ++ q11 ++ q12 ++ q13), (q14 ++ q15 ++ q16 ++ q17), (q18 ++ q19 ++ q20 ++ q21), (q22 ++ q23 ++ q24 ++ q25), (q26 ++ q27 ++ q28 ++ q29), (q30 ++ q31 ++ c54 ++ c55), W14, W15])
    (w0 w1 w2 w3 w4 w5 w6 w7 ew u104 u140 u148 u152 u700 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226de8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (kk : s.readReg64 (.gpr 23#5) = 0x200708#64) (kw : s.readReg64 (.gpr 24#5) = (s.sp + 432#64))
    (hd8 : BitVec.truncate 64 (s.readVReg128 8#5) = (W15 ++ W14)) (ht : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 t)
    (hq : Qregs s c54 c55 [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31])
    (next : ∀ sf : State, sf.pc = (if t + 1#32 = ew then 0x227080#64 else 0x226de8#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (t + 1#32) →
      Qregs sf c54 c55 (trunc32 (Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7] B)) → True → KeepRegsV [23#5, 24#5] s sf →
      ∀ last : BitVec 32, SepWP Harness.Text.textProg target sf
        (IMem s.sp W0 W1 W2 W3 W14 W15 c16 c17 w0 w1 w2 w3 w4 w5 w6 w7 ew (BitVec.setWidth 32 (t.extractLsb' 8 8)) (0#16 ++ (t.extractLsb' 0 8) ++ 0#8) ((t.extractLsb' 16 8) ++ (t.extractLsb' 24 8) ++ c17 ++ c16) last t (trunc32 (Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7] B)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (IMem s.sp W0 W1 W2 W3 W14 W15 c16 c17 w0 w1 w2 w3 w4 w5 w6 w7 ew u104 u140 u148 u152 u700 [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31] ∗ F) post := by
  obtain ⟨hi16, h28, h19, h25, h26, h29, h20, h6⟩ := hq
  simp only [List.getElem!_cons_zero,List.getElem!_cons_succ] at h28 h19 h25 h26 h29 h20 h6
  let St := ((s.sp + 72#64) ↦₃₂ w1) ∗
       ((s.sp + 76#64) ↦₃₂ w2) ∗
       ((s.sp + 80#64) ↦₃₂ w3) ∗
       ((s.sp + 84#64) ↦₃₂ w5) ∗
       ((s.sp + 88#64) ↦₃₂ w6) ∗
       ((s.sp + 92#64) ↦₃₂ w7) ∗
       ((s.sp + 96#64) ↦₃₂ w0) ∗
       ((s.sp + 100#64) ↦₃₂ w4)
  let e := ((s.sp + 144#64) ↦₃₂ ew)
  refine Sched.pre_eq ?_ (prime hms s W0 W1 W2 W3 W14 W15 c16 c17 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 c54 c55 (t.extractLsb' 0 8) (t.extractLsb' 8 8) (t.extractLsb' 16 8) (t.extractLsb' 24 8) hi16 u104 u140 u148 u152 u700
    B hB (memRegion (s.sp + 176#64) 256 ∗ St ∗ e ∗ KTab ∗ F) _ _ hpc hrun hal kw
    hd8 (by rw [← Chain16.t_bytes]; exact ht) h28 h19 h25 h26 h29 h20 h6 ?_)
  · simp only [IMem, St,e,List.getElem!_cons_zero,List.getElem!_cons_succ]; frame_perm
  intro s1 pc1 run1 al1 sp1 hi k1
  let old := ((s.sp + 696#64) ↦₃₂ (q25 ++ q24 ++ q23 ++ q22)) ∗
       ((s.sp + 156#64) ↦₃₂ (q29 ++ q28 ++ q27 ++ q26)) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.setWidth 32 (t.extractLsb' 8 8)) ∗
       ((s.sp + 148#64) ↦₃₂ ((t.extractLsb' 16 8) ++ (t.extractLsb' 24 8) ++ c17 ++ c16)) ∗
       ((s.sp + 700#64) ↦₃₂ ((t.extractLsb' 24 8) ++ (t.extractLsb' 16 8) ++ (t.extractLsb' 8 8) ++ (t.extractLsb' 0 8))) ∗
       ((s.sp + 152#64) ↦₃₂ (c55 ++ c54 ++ q31 ++ q30)) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ (t.extractLsb' 0 8) ++ 0#8)) ∗ ((s.sp + 108#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((s.sp + 120#64) ↦₆₄ (W3 ++ W2))
  refine Sched.pre_eq ?_ (middle hmc s1 B w0 w1 w2 w3 w4 w5 w6 w7 (old ∗ e ∗ F) _ _ pc1 run1 al1
    ((k1.1 23#5 (by decide)).trans kk) (by rw [k1.1 24#5 (by decide),kw,sp1])
    hi ?_)
  · simp only [St,old,sp1]; frame_perm
  intro s2 r hr pc2 run2 al2 sp2 h16 h15 h11 h12 h18 h10 h8 h9 h3 h7 h5 h4 h21 h30 h22 h27 k2
  have kp := k1.trans k2.toV
  refine Sched.pre_eq ?_ (p3 s2 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2 w0 w1 w2 w3 w4 w5 w6 w7 t ew
    (c55 ++ c54 ++ q31 ++ q30) (q25 ++ q24 ++ q23 ++ q22) (q29 ++ q28 ++ q27 ++ q26)
    (memRegion (s.sp + 176#64) 256 ∗ KTab ∗ St ∗ ((s.sp + 108#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((s.sp + 120#64) ↦₆₄ (W3 ++ W2)) ∗
     ((s.sp + 104#64) ↦₃₂ BitVec.setWidth 32 (t.extractLsb' 8 8)) ∗
       ((s.sp + 148#64) ↦₃₂ ((t.extractLsb' 16 8) ++ (t.extractLsb' 24 8) ++ c17 ++ c16)) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ (t.extractLsb' 0 8) ++ 0#8)) ∗ F)
    _ _ pc2 run2 al2 h16 h15 h11 h12 h18 h10 h8 h9 h3 h7 h5 h4 h21 h30 h22 h27 ?_)
  · simp only [old,St,e,sp2,sp1,← Chain16.t_bytes]; frame_perm
  intro sf pc run al sp tick qout0 qout1 qout2 qout3 qout4 qout5 qout6 ky
  refine Sched.pre_eq ?_ (next sf pc run al (sp.trans (sp2.trans sp1)) tick ?_ ?_
    (kp.trans ky) (c55 ++ c54 ++ q31 ++ q30))
  · rw [SF256.compress_eq _ _ _ _ _ _ _ _ _ r hr, trunc32,digest8]
    simp only [sp2,sp1,IMem,St,List.take_succ_cons,List.take_zero,
      List.getElem!_cons_zero,List.getElem!_cons_succ]
    frame_perm
  · rw [SF256.compress_eq _ _ _ _ _ _ _ _ _ r hr, trunc32,digest8]
    simp only [Qregs,List.take_succ_cons,List.take_zero,List.getElem!_cons_zero,List.getElem!_cons_succ]
    refine ⟨((r.1 + w0).extractLsb' 0 8 ++ (r.1 + w0).extractLsb' 8 8), qout0, qout1, qout2, qout3, qout4, qout5, ?_⟩
    rw [qout6, Chain16.x6_eq]
  · trivial

end Harness.Sha2.Chain32
