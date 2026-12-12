import Harness.Sha2.Chain24Block
import Harness.Sha2.Chain24Spec
import Harness.Sha2.SchedOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude

open Chain16 (shl_ofNat ofNat_add1)

theorem enc32_one (p : BitVec 64) (w : BitVec 32) : (p ↦ₛ enc32 [w]) = (p ↦₃₂ w) := by
  rw [pointsTo32_eq_pointsToBytes]
  simp [enc32]

theorem carveRw (p : BitVec 64) (L : List (BitVec 32)) (i : Nat) (hi : i < L.length) :
    (p ↦ₛ enc32 L) = ((p ↦ₛ enc32 (L.take i)) ∗ ((p + BitVec.ofNat 64 i <<< 2) ↦₃₂ L.getD i 0#32) ∗
      ((p + BitVec.ofNat 64 (4 * (i + 1))) ↦ₛ enc32 (L.drop (i + 1)))) := by
  have hL : L = L.take i ++ [L.getD i 0#32] ++ L.drop (i + 1) := by
    have hg : L.getD i 0#32 = L[i] := by simp [hi]
    rw [hg, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  conv => lhs; rw [hL]
  have ht : (L.take i).length = i := List.length_take_of_le (by omega)
  rw [enc32_append, enc32_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_append, enc32_length, ht, List.length_singleton]
  rw [enc32_one, shl_ofNat, sepConj_assoc]
  congr 3

theorem carve (ro : Bool) (p : BitVec 64) (L : List (BitVec 32)) (i : Nat) (hi : i < L.length) :
    bounds ro p L = (bounds ro p (L.take i) ∗ lim ro (p + BitVec.ofNat 64 i <<< 2) (L.getD i 0#32) ∗
      bounds ro (p + BitVec.ofNat 64 (4 * (i + 1))) (L.drop (i + 1))) := by
  cases ro
  · exact carveRw _ _ _ hi
  · exact Chain16.carve _ _ _ hi

theorem cstep_length (st : List (BitVec 32)) (B : List (BitVec 8)) (t : Nat) (hB : B.length = 64) :
    (cstep st B t).length = 64 := by
  have ht : ∀ B', (trunc24 (Spec.SHA256.compress st B')).length = 24 :=
    fun B' => trunc24_length _ (Kg24.compress_length _ _)
  simp [cstep, hB, ht, toByte_length]

theorem citer_length (st : List (BitVec 32)) (B : List (BitVec 8)) (s e : Nat) (hB : B.length = 64) :
    (citer st B s e).length = 64 := by
  unfold citer
  generalize List.range (e - s) = l
  induction l generalizing B with
  | nil => exact hB
  | cons j l ih => exact ih _ (cstep_length _ _ _ hB)

theorem blockAt_length (bs : List (BitVec 8)) (i : Nat) (h : 64 * (i + 1) ≤ bs.length) :
    (Spec.SHA256.blockAt bs i).length = 64 := by
  simp [Spec.SHA256.blockAt]; omega

theorem chainOut_succ (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) (i : Nat) :
    chainOut st bs sL eL (i + 1) = chainOut st bs sL eL i ++
      citer st (Spec.SHA256.blockAt bs i) (sL.getD i 0#32).toNat (eL.getD i 0#32).toNat := by
  simp only [chainOut, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem chainOut_length (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) :
    ∀ i, 64 * i ≤ bs.length → (chainOut st bs sL eL i).length = 64 * i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    rw [chainOut_succ, List.length_append, ih (by omega)]
    rw [citer_length _ _ _ _ (blockAt_length bs i h)]
    omega

theorem drop_block (bs : List (BitVec 8)) (i : Nat) :
    bs.drop (64 * i) = Spec.SHA256.blockAt bs i ++ bs.drop (64 * (i + 1)) := by
  rw [Spec.SHA256.blockAt, show 64 * (i + 1) = 64 * i + 64 by omega, ← List.drop_drop, List.take_append_drop]

theorem bsplit (st : List (BitVec 32)) (bp : BitVec 64) (bs : List (BitVec 8)) (sL eL : List (BitVec 32))
    (i : Nat) (h : 64 * (i + 1) ≤ bs.length) :
    (bp ↦ₛ (chainOut st bs sL eL i ++ bs.drop (64 * i))) =
      ((bp ↦ₛ chainOut st bs sL eL i) ∗ ((bp + BitVec.ofNat 64 i <<< 6) ↦ₛ Spec.SHA256.blockAt bs i) ∗
        ((bp + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ bs.drop (64 * (i + 1)))) := by
  rw [drop_block, pointsToBytes_append, pointsToBytes_append, chainOut_length _ _ _ _ _ (by omega),
    blockAt_length _ _ h, shl_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 4
  all_goals omega

theorem bmerge (st : List (BitVec 32)) (bp : BitVec 64) (bs : List (BitVec 8)) (sL eL : List (BitVec 32))
    (i : Nat) (h : 64 * (i + 1) ≤ bs.length) :
    ((bp ↦ₛ chainOut st bs sL eL i) ∗
      ((bp + BitVec.ofNat 64 i <<< 6) ↦ₛ citer st (Spec.SHA256.blockAt bs i) (sL.getD i 0#32).toNat
        (eL.getD i 0#32).toNat) ∗
      ((bp + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ bs.drop (64 * (i + 1)))) =
    (bp ↦ₛ (chainOut st bs sL eL (i + 1) ++ bs.drop (64 * (i + 1)))) := by
  rw [chainOut_succ, List.append_assoc, pointsToBytes_append, pointsToBytes_append, chainOut_length _ _ _ _ _ (by omega),
    citer_length _ _ _ _ (blockAt_length _ _ h), shl_ofNat]
  have e1 : bp + BitVec.ofNat 64 (64 * i) + 64#64 = bp + BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, show (2:Nat) ^ 6 * i = 64 * i by omega]

set_option maxHeartbeats 16000000 in
/-- Scan the caller's blocks in order, retaining both slices with exactly their initial permissions. -/
theorem oloop (hms : MemsetOk) (hmc : MemcpyOk) (rs re : Bool)
    (bp c3 c5 : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32)
    (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) (len : Nat) (hbs : bs.length = 64 * len)
    (hsl : len ≤ sL.length) (hel : len ≤ eL.length) (hn : len < 2 ^ 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (k i : Nat) (s : State) (u : Local), i + k + 1 = len →
    s.pc = 0x21fb98#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 13#5) = bp →
    s.readReg64 (.gpr 7#5) = (BitVec.ofNat 64 i) →
    s.readReg64 (.gpr 26#5) = c3 →
    s.readReg64 (.gpr 2#5) = (BitVec.ofNat 64 len) →
    s.readReg64 (.gpr 23#5) = 0x200708#64 →
    s.readReg64 (.gpr 24#5) = (s.sp + 448#64) →
    s.readReg64 (.gpr 20#5) = (s.sp + 192#64) →
    (∀ sf : State, sf.pc = 0x2200a8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      KeepRegsV [20#5, 23#5, 24#5] s sf → ∀ z : Local,
      SepWP Harness.Text.textProg target sf
        (CMem s.sp bp c3 c5 (BitVec.ofNat 64 len) w0 w1 w2 w3 w4 w5 w6 w7 z ∗
        bounds rs c3 sL ∗ bounds re c5 eL ∗ (bp ↦ₛ chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL len) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (CMem s.sp bp c3 c5 (BitVec.ofNat 64 len) w0 w1 w2 w3 w4 w5 w6 w7 u ∗
        bounds rs c3 sL ∗ bounds re c5 eL ∗ (bp ↦ₛ (chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL i ++ bs.drop (64 * i))) ∗ F) post := by
  intro k
  induction k
  all_goals
    intro i s u hi pc run al o13 o7 o26 o2 o23 o24 o20 next
    have hs : i < sL.length := by omega
    have he : i < eL.length := by omega
    have hb : 64 * (i + 1) ≤ bs.length := by omega
    let L := bounds rs c3 (sL.take i) ∗ bounds re c5 (eL.take i) ∗
      bounds rs (c3 + BitVec.ofNat 64 (4 * (i + 1))) (sL.drop (i + 1)) ∗
      bounds re (c5 + BitVec.ofNat 64 (4 * (i + 1))) (eL.drop (i + 1)) ∗
      (bp ↦ₛ chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL i) ∗
      ((bp + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ bs.drop (64 * (i + 1))) ∗ F
    refine Sched.pre_eq ?_ (oneBlock hms hmc rs re s bp c3 c5 (bp + (BitVec.ofNat 64 i) <<< 6)
      (BitVec.ofNat 64 i) (BitVec.ofNat 64 len) _ (blockAt_length _ _ hb) w0 w1 w2 w3 w4 w5 w6 w7 (sL.getD i 0#32) (eL.getD i 0#32)
      u L _ _ pc run al o23 o24 o20 o13 o7 o26 o2 rfl ?_)
    · rw [carve rs _ _ _ hs,carve re _ _ _ he,bsplit _ _ _ _ _ _ hb]; unfold L; frame_perm
    intro t pc' run' al' sp g13 g7 g26 g2 kp z
    rw [ofNat_add1] at pc' g7
    refine Sched.pre_eq (P' := CMem s.sp bp c3 c5 (BitVec.ofNat 64 len) w0 w1 w2 w3 w4 w5 w6 w7 z ∗
        bounds rs c3 sL ∗ bounds re c5 eL ∗ (bp ↦ₛ (chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL (i + 1) ++ bs.drop (64 * (i + 1)))) ∗ F) ?_ ?_
    · rw [carve rs _ _ _ hs,carve re _ _ _ he,← bmerge _ _ _ _ _ _ hb]; unfold L; frame_perm
  · have h : i+1 = len := by omega
    rw [h,ite_eq_left rfl] at pc'
    rw [h,List.drop_eq_nil_of_le (by omega),List.append_nil]
    exact next t pc' run' al' sp kp z
  · rename_i k ih
    have h : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 len := by bv_omega
    rw [ite_eq_right h] at pc'
    rw [← sp]
    refine ih (i+1) t z (by omega) pc' run' al' g13 g7 g26 g2
      (by rw [kp.1 23#5 (by decide),o23]) (by rw [kp.1 24#5 (by decide),o24,sp]) (by rw [kp.1 20#5 (by decide),o20,sp]) ?_
    intro sf pf rf af spf kf u'
    rw [sp]
    exact next sf pf rf af (spf.trans sp) (kp.trans kf) u'

end Harness.Sha2.Chain24
