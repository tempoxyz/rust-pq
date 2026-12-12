import Harness.Sha2.Chain32Step
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude

theorem bw_blk (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (t : Nat) (ht : t < 2 ^ 32) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 : BitVec 8) :
    Spec.SHA256.blockWords (blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] t [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31]) =
      [(b0 ++ b1 ++ b2 ++ b3), (b4 ++ b5 ++ b6 ++ b7), (b8 ++ b9 ++ b10 ++ b11), (b12 ++ b13 ++ b14 ++ b15), (b16 ++ b17 ++ ((BitVec.ofNat 32 t).extractLsb' 24 8) ++ ((BitVec.ofNat 32 t).extractLsb' 16 8)), (((BitVec.ofNat 32 t).extractLsb' 8 8) ++ ((BitVec.ofNat 32 t).extractLsb' 0 8) ++ q0 ++ q1), (q2 ++ q3 ++ q4 ++ q5), (q6 ++ q7 ++ q8 ++ q9), (q10 ++ q11 ++ q12 ++ q13), (q14 ++ q15 ++ q16 ++ q17), (q18 ++ q19 ++ q20 ++ q21), (q22 ++ q23 ++ q24 ++ q25), (q26 ++ q27 ++ q28 ++ q29), (q30 ++ q31 ++ b54 ++ b55), (b56 ++ b57 ++ b58 ++ b59), (b60 ++ b61 ++ b62 ++ b63)] := by
  have h4 : Spec.toByte t 4 = [(BitVec.ofNat 32 t).extractLsb' 24 8, (BitVec.ofNat 32 t).extractLsb' 16 8,
      (BitVec.ofNat 32 t).extractLsb' 8 8, (BitVec.ofNat 32 t).extractLsb' 0 8] := by
    have := SF256.toByte4 (BitVec.ofNat 32 t)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht] at this
  rw [blkOf,h4]
  rfl

theorem lenQ {α : Type} (q : List α) (h : q.length = 32) :
    ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31, q = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31] :=
  match q, h with
  | [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31], _ => ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, rfl⟩

set_option maxHeartbeats 16000000 in
/-- Any positive number of in-place chain steps. -/
theorem iloop (hms : MemsetOk) (hmc : MemcpyOk) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) (P : List (BitVec 8))
    (W0 W1 W2 W3 W14 W15 : BitVec 32) (c16 c17 c54 c55 : BitVec 8)
    (hBW : ∀ (t : Nat) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 : BitVec 8), t < 2 ^ 32 →
      Spec.SHA256.blockWords (blkOf P t [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31]) = [W0, W1, W2, W3, (c16 ++ c17 ++ ((BitVec.ofNat 32 t).extractLsb' 24 8) ++ ((BitVec.ofNat 32 t).extractLsb' 16 8)), (((BitVec.ofNat 32 t).extractLsb' 8 8) ++ ((BitVec.ofNat 32 t).extractLsb' 0 8) ++ q0 ++ q1), (q2 ++ q3 ++ q4 ++ q5), (q6 ++ q7 ++ q8 ++ q9), (q10 ++ q11 ++ q12 ++ q13), (q14 ++ q15 ++ q16 ++ q17), (q18 ++ q19 ++ q20 ++ q21), (q22 ++ q23 ++ q24 ++ q25), (q26 ++ q27 ++ q28 ++ q29), (q30 ++ q31 ++ c54 ++ c55), W14, W15])
    (e : Nat) (he : e < 2 ^ 32) :
    ∀ (r t : Nat) (q : List (BitVec 8)) (s : State) (u104 u140 u148 u152 u700 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    t + r + 1 = e → q.length = 32 →
    s.pc = 0x226de8#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 23#5) = 0x200708#64 →
    s.readReg64 (.gpr 24#5) = (s.sp + 432#64) →
    BitVec.truncate 64 (s.readVReg128 8#5) = W15 ++ W14 → s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (BitVec.ofNat 32 t) →
    Qregs s c54 c55 q →
    (∀ sf : State, sf.pc = 0x227080#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      Qregs sf c54 c55 (G [w0, w1, w2, w3, w4, w5, w6, w7] P q t (r + 1)) → True → KeepRegsV [23#5, 24#5] s sf →
      ∀ last : BitVec 32, SepWP Harness.Text.textProg target sf
        (IMem s.sp W0 W1 W2 W3 W14 W15 c16 c17 w0 w1 w2 w3 w4 w5 w6 w7 (BitVec.ofNat 32 e) (BitVec.setWidth 32 ((BitVec.ofNat 32 (t + r)).extractLsb' 8 8)) (0#16 ++ ((BitVec.ofNat 32 (t + r)).extractLsb' 0 8) ++ 0#8) (((BitVec.ofNat 32 (t + r)).extractLsb' 16 8) ++ ((BitVec.ofNat 32 (t + r)).extractLsb' 24 8) ++ c17 ++ c16) last (BitVec.ofNat 32 (t + r)) (G [w0, w1, w2, w3, w4, w5, w6, w7] P q t (r + 1)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (IMem s.sp W0 W1 W2 W3 W14 W15 c16 c17 w0 w1 w2 w3 w4 w5 w6 w7 (BitVec.ofNat 32 e) u104 u140 u148 u152 u700 q ∗ F) post := by
  intro r
  induction r
  all_goals
    intro t q s u104 u140 u148 u152 u700 F target post hte hq pc run al kk kw hd8 ht hQ next
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, rfl⟩ := lenQ q hq
    refine istep hms hmc s W0 W1 W2 W3 W14 W15 c16 c17 c54 c55 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 (BitVec.ofNat 32 t) _
      (hBW t q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 (by omega)) w0 w1 w2 w3 w4 w5 w6 w7 (BitVec.ofNat 32 e) u104 u140 u148 u152 u700
      F target post pc run al kk kw hd8 ht hQ ?_
    intro u p uok ua usp tick up hat keep last
    rw [Chain16.ofNat_succ32] at tick p
  · rw [ite_eq_left (by rw [← hte, Nat.add_zero])] at p
    exact next u p uok ua usp up hat keep last
  · rename_i r ih
    have hne : BitVec.ofNat 32 (t + 1) ≠ BitVec.ofNat 32 e := by bv_omega
    rw [ite_eq_right hne] at p
    rw [← usp]
    refine ih (t + 1) (hstep [w0, w1, w2, w3, w4, w5, w6, w7] P t [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31]) u (BitVec.setWidth 32 ((BitVec.ofNat 32 t).extractLsb' 8 8)) (0#16 ++ ((BitVec.ofNat 32 t).extractLsb' 0 8) ++ 0#8) (((BitVec.ofNat 32 t).extractLsb' 16 8) ++ ((BitVec.ofNat 32 t).extractLsb' 24 8) ++ c17 ++ c16) last (BitVec.ofNat 32 t) F target post
      (by omega) (hstep_length _ _ _ _) p uok ua ((keep.1 23#5 (by decide)).trans kk)
      (by rw [keep.1 24#5 (by decide),kw,usp])
      (by rw [Chain16.d8_keep keep.2.2,hd8]) tick up ?_
    intro sf pc' run' al' sp' q' hat' k' last'
    have add : t + 1 + r = t + (r+1) := by omega

    rw [usp,add]
    rw [G_succ (r := r+1)] at next
    exact next sf pc' run' al' (sp'.trans usp) q' hat' (keep.trans k') last'

end Harness.Sha2.Chain32
