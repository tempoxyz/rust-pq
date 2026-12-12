import Harness.Sha2.Chain24Prime
import Harness.Sha2.Chain24P3
import Harness.Sha2.Chain24Iter
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude

/-- The high half of the first register is dead. Two bytes beyond
the value, at the other end, are live and must survive every hash. -/
def Qregs (s : State) (c46 c47 : BitVec 8) (q : List (BitVec 8)) : Prop :=
  ∃ h16 : BitVec 16,
    s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (h16 ++ q[1]! ++ q[0]!) ∧
    s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (q[5]! ++ q[4]! ++ q[3]! ++ q[2]!) ∧
    s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (q[9]! ++ q[8]! ++ q[7]! ++ q[6]!) ∧
    s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 (q[17]! ++ q[16]! ++ q[15]! ++ q[14]!) ∧
    s.readReg64 (.gpr 0#5) = BitVec.setWidth 64 (q[21]! ++ q[20]! ++ q[19]! ++ q[18]!) ∧
    s.readReg64 (.gpr 17#5) = BitVec.setWidth 64 (c47 ++ c46 ++ q[23]! ++ q[22]!)

def IMem (a : BitVec 64) (W0 W1 W2 W3 W12 W13 W14 W15 : BitVec 32) (c16 c17 : BitVec 8)
    (w0 w1 w2 w3 w4 w5 w6 w7 ew u88 u144 u148 u152 : BitVec 32) (q : List (BitVec 8)) : SepProp :=
  memRegion (a + 192#64) 256 ∗ memRegion (a + 448#64) 256 ∗ KTab ∗
       ((a + 56#64) ↦₃₂ w1) ∗
       ((a + 60#64) ↦₃₂ w2) ∗
       ((a + 64#64) ↦₃₂ w3) ∗
       ((a + 68#64) ↦₃₂ w5) ∗
       ((a + 72#64) ↦₃₂ w0) ∗
       ((a + 76#64) ↦₃₂ w7) ∗
       ((a + 80#64) ↦₃₂ w6) ∗
       ((a + 84#64) ↦₃₂ w4) ∗ ((a + 140#64) ↦₃₂ ew) ∗
       ((a + 92#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((a + 96#64) ↦₆₄ (W13 ++ W12)) ∗
       ((a + 104#64) ↦₆₄ (W15 ++ W14)) ∗
       ((a + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((a + 120#64) ↦₆₄ (W3 ++ W2)) ∗ ((a + 156#64) ↦₃₂ (q[13]! ++ q[12]! ++ q[11]! ++ q[10]!)) ∗ ((a + 88#64) ↦₃₂ u88) ∗
       ((a + 144#64) ↦₃₂ u144) ∗
       ((a + 148#64) ↦₃₂ u148) ∗
       ((a + 152#64) ↦₃₂ u152)

set_option maxHeartbeats 16000000 in
theorem istep (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (W0 W1 W2 W3 W12 W13 W14 W15 : BitVec 32) (c16 c17 c46 c47 : BitVec 8)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 : BitVec 8) (t : BitVec 32) (B : List (BitVec 8))
    (hB : Spec.SHA256.blockWords B = [W0, W1, W2, W3, (c16 ++ c17 ++ (t.extractLsb' 24 8) ++ (t.extractLsb' 16 8)), ((t.extractLsb' 8 8) ++ (t.extractLsb' 0 8) ++ q0 ++ q1), (q2 ++ q3 ++ q4 ++ q5), (q6 ++ q7 ++ q8 ++ q9), (q10 ++ q11 ++ q12 ++ q13), (q14 ++ q15 ++ q16 ++ q17), (q18 ++ q19 ++ q20 ++ q21), (q22 ++ q23 ++ c46 ++ c47), W12, W13, W14, W15])
    (w0 w1 w2 w3 w4 w5 w6 w7 ew u88 u144 u148 u152 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21fe38#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (kk : s.readReg64 (.gpr 23#5) = 0x200708#64) (kw : s.readReg64 (.gpr 24#5) = (s.sp + 448#64))
    (kc : s.readReg64 (.gpr 20#5) = (s.sp + 192#64)) (ht : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 t)
    (hq : Qregs s c46 c47 [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23])
    (next : ∀ sf : State, sf.pc = (if t + 1#32 = ew then 0x220084#64 else 0x21fe38#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (t + 1#32) →
      Qregs sf c46 c47 (trunc24 (Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7] B)) → sf.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (0#16 ++ (t.extractLsb' 0 8) ++ 0#8) → KeepRegsV [20#5, 23#5, 24#5] s sf →
      ∀ last : BitVec 32, SepWP Harness.Text.textProg target sf
        (IMem s.sp W0 W1 W2 W3 W12 W13 W14 W15 c16 c17 w0 w1 w2 w3 w4 w5 w6 w7 ew (BitVec.setWidth 32 (t.extractLsb' 8 8)) ((t.extractLsb' 16 8) ++ (t.extractLsb' 24 8) ++ c17 ++ c16) t last (trunc24 (Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7] B)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (IMem s.sp W0 W1 W2 W3 W12 W13 W14 W15 c16 c17 w0 w1 w2 w3 w4 w5 w6 w7 ew u88 u144 u148 u152 [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23] ∗ F) post := by
  obtain ⟨hi16, h26, h21, h22, h4, h0, h17⟩ := hq
  simp only [List.getElem!_cons_zero,List.getElem!_cons_succ] at h26 h21 h22 h4 h0 h17
  let St := ((s.sp + 56#64) ↦₃₂ w1) ∗
       ((s.sp + 60#64) ↦₃₂ w2) ∗
       ((s.sp + 64#64) ↦₃₂ w3) ∗
       ((s.sp + 68#64) ↦₃₂ w5) ∗
       ((s.sp + 72#64) ↦₃₂ w0) ∗
       ((s.sp + 76#64) ↦₃₂ w7) ∗
       ((s.sp + 80#64) ↦₃₂ w6) ∗
       ((s.sp + 84#64) ↦₃₂ w4)
  let e := ((s.sp + 140#64) ↦₃₂ ew)
  refine Sched.pre_eq ?_ (prime hms s W0 W1 W2 W3 W12 W13 W14 W15 c16 c17 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 c46 c47 (t.extractLsb' 0 8) (t.extractLsb' 8 8) (t.extractLsb' 16 8) (t.extractLsb' 24 8) hi16 u88 u144 u148 u152
    B hB (memRegion (s.sp + 192#64) 256 ∗ St ∗ e ∗ KTab ∗ F) _ _ hpc hrun hal kw
    (by rw [← Chain16.t_bytes]; exact ht) h26 h21 h22 h4 h0 h17 ?_)
  · simp only [IMem, St,e,List.getElem!_cons_zero,List.getElem!_cons_succ]; frame_perm
  intro s1 pc1 run1 al1 sp1 hi hat k1
  let old := ((s.sp + 156#64) ↦₃₂ (q13 ++ q12 ++ q11 ++ q10)) ∗
       ((s.sp + 88#64) ↦₃₂ BitVec.setWidth 32 (t.extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ ((t.extractLsb' 16 8) ++ (t.extractLsb' 24 8) ++ c17 ++ c16)) ∗
       ((s.sp + 148#64) ↦₃₂ ((t.extractLsb' 24 8) ++ (t.extractLsb' 16 8) ++ (t.extractLsb' 8 8) ++ (t.extractLsb' 0 8))) ∗
       ((s.sp + 152#64) ↦₃₂ (c47 ++ c46 ++ q23 ++ q22)) ∗ ((s.sp + 92#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 96#64) ↦₆₄ (W13 ++ W12)) ∗
       ((s.sp + 104#64) ↦₆₄ (W15 ++ W14)) ∗
       ((s.sp + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((s.sp + 120#64) ↦₆₄ (W3 ++ W2))
  refine Sched.pre_eq ?_ (middle hmc s1 B w0 w1 w2 w3 w4 w5 w6 w7 (old ∗ e ∗ F) _ _ pc1 run1 al1
    ((k1.1 23#5 (by decide)).trans kk) (by rw [k1.1 24#5 (by decide),kw,sp1])
    (by rw [k1.1 20#5 (by decide),kc,sp1]) hi ?_)
  · simp only [St,old,sp1]; frame_perm
  intro s2 r hr pc2 run2 al2 sp2 h16 h15 h9 h10 h18 h8 h27 h28 h19 h25 h5 h30 k2
  have kp := k1.trans k2.toV
  refine Sched.pre_eq ?_ (p3 s2 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 w0 w1 w2 w3 w4 w5 t ew
    (c47 ++ c46 ++ q23 ++ q22) (q13 ++ q12 ++ q11 ++ q10)
    (memRegion (s.sp + 192#64) 256 ∗ KTab ∗ St ∗ ((s.sp + 92#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 96#64) ↦₆₄ (W13 ++ W12)) ∗
       ((s.sp + 104#64) ↦₆₄ (W15 ++ W14)) ∗
       ((s.sp + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((s.sp + 120#64) ↦₆₄ (W3 ++ W2)) ∗
     ((s.sp + 88#64) ↦₃₂ BitVec.setWidth 32 (t.extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ ((t.extractLsb' 16 8) ++ (t.extractLsb' 24 8) ++ c17 ++ c16)) ∗ F)
    _ _ pc2 run2 al2 h16 h15 h9 h10 h18 h8 h27 h28 h19 h25 h5 h30 ?_)
  · simp only [old,St,e,sp2,sp1,← Chain16.t_bytes]; frame_perm
  intro sf pc run al sp tick qout0 qout1 qout2 qout3 qout4 qout5 ky
  refine Sched.pre_eq ?_ (next sf pc run al (sp.trans (sp2.trans sp1)) tick ?_ ?_
    (kp.trans ky.toV) (c47 ++ c46 ++ q23 ++ q22))
  · rw [SF256.compress_eq _ _ _ _ _ _ _ _ _ r hr, trunc24,digest8]
    simp only [sp2,sp1,IMem,St,List.take_succ_cons,List.take_zero,
      List.getElem!_cons_zero,List.getElem!_cons_succ]
    frame_perm
  · rw [SF256.compress_eq _ _ _ _ _ _ _ _ _ r hr, trunc24,digest8]
    simp only [Qregs,List.take_succ_cons,List.take_zero,List.getElem!_cons_zero,List.getElem!_cons_succ]
    refine ⟨((r.1 + w0).extractLsb' 0 8 ++ (r.1 + w0).extractLsb' 8 8), qout0, qout1, qout2, qout3, qout4, ?_⟩
    rw [qout5, Chain16.x6_eq]
  · exact ky.2.1.trans (k2.2.1.trans hat)

end Harness.Sha2.Chain24
