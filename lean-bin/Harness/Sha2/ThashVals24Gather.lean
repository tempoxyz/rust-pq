import Harness.Sha2.ThashVals24Code
import Harness.Sha2.ThashVals24Copy
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals24
open Harness.Sha2.Kg24 Harness.Adrs
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem advance (hmc : MemcpyOk) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hb : bs.length = 3264) (k : Nat) (hk : k < 51) (s : State) (bp : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x220b18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h21 : s.readReg64 (.gpr 21#5) = bp + BitVec.ofNat 64 (64 * k + 22))
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (22 + 24 * k))
    (h23 : s.readReg64 (.gpr 23#5) = (s.sp + 16#64))
    (next : ∀ sf : State, sf.pc = (if k + 1 = 51 then 0x220b38#64 else 0x220b18#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 21#5) = bp + BitVec.ofNat 64 (64 * (k+1) + 22) →
      sf.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (22 + 24 * (k+1)) →
      KeepRegs [19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 16#64) ↦ₛ (ac ++ vpre bs (k+1))) ∗
       ((s.sp + BitVec.ofNat 64 (38 + 24 * (k+1))) ↦ₛ List.replicate (2282 - 24 * (k+1)) 0#8) ∗
       (bp ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦ₛ (ac ++ vpre bs k)) ∗
       ((s.sp + BitVec.ofNat 64 (38 + 24 * k)) ↦ₛ List.replicate (2282 - 24 * k) 0#8) ∗
       (bp ↦ₛ bs) ∗ F) post := by
  have hcode := tv_hasCode
  wp_sym_steps 4
  refine mc_one hmc ac bs hac hb k hk _ s.sp bp 0x220b28#64 F target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm]; bv_omega
  · simp [wp_norm]
  · simp [wp_norm]
  intro t pc run al sp cs
  obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,fp,v⟩ := cs
  simp only [wp_norm] at sp c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 fp v
  rw [h21] at c21
  rw [h22] at c22
  wp_sym_steps 4
  have e1 : bp + BitVec.ofNat 64 (64 * k + 22) + 64#64 = bp + BitVec.ofNat 64 (64 * (k+1) + 22) := by
    rw [BitVec.add_assoc];congr 1;bv_omega
  have e2 : BitVec.ofNat 64 (22 + 24 * k) + 24#64 = BitVec.ofNat 64 (22 + 24 * (k+1)) := by bv_omega
  refine next _ ?_ (by simp [wp_norm,run])
    (by unfold State.spAligned at *; simpa [wp_norm] using al) (by simpa [wp_norm] using sp)
    (by simp [wp_norm,e1]) (by simp [wp_norm,e2]) ?_
  · simp only [wp_norm]
    rw [e2]
    by_cases h : k+1 = 51
    · have e : k = 50 := by omega
      subst k; simp
    · have ne : BitVec.ofNat 64 (22 + 24 * (k+1)) ≠ 1246#64 := by
        intro q; have := congrArg BitVec.toNat q; simp only [BitVec.toNat_ofNat] at this; omega
      simp [ne] <;> omega
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp at hr;rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] <;> assumption
    · simp [wp_norm];exact fp
    · simp [wp_norm];exact v

theorem gather (hmc : MemcpyOk) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hb : bs.length = 3264) (bp : BitVec 64) (r : Nat) :
    ∀ (k : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop), k + r + 1 = 51 →
    s.pc = 0x220b18#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 21#5) = bp + BitVec.ofNat 64 (64 * k + 22) →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (22 + 24 * k) → s.readReg64 (.gpr 23#5) = (s.sp + 16#64) →
    (∀ sf : State, sf.pc = 0x220b38#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      KeepRegs [19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 16#64) ↦ₛ (ac ++ vpre bs 51)) ∗
       ((s.sp + BitVec.ofNat 64 (38 + 24 * 51)) ↦ₛ List.replicate (2282 - 24 * 51) 0#8) ∗
       (bp ↦ₛ bs) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦ₛ (ac ++ vpre bs k)) ∗
       ((s.sp + BitVec.ofNat 64 (38 + 24 * k)) ↦ₛ List.replicate (2282 - 24 * k) 0#8) ∗
       (bp ↦ₛ bs) ∗ F) post := by
  induction r
  all_goals
    intro k s F tg post bound pc run al x y p next
    refine advance hmc ac bs hac hb k (by omega) s bp F tg post pc run al x y p ?_
    intro t pc' run' al' sp x' y' k1
  · have last : k+1=51 := by omega
    rw [ite_eq_left last] at pc'
    rw [last]
    exact next t pc' run' al' sp k1
  · rename_i r ih
    rw [ite_eq_right (by omega : k+1 ≠ 51)] at pc'
    rw [← sp]
    refine ih (k+1) t F tg post (by omega) pc' run' al' x' y' (by rw [k1.1 23#5 (by decide),p,sp]) ?_
    intro sf pf rf af spf k2
    rw [sp]
    exact next sf pf rf af (spf.trans sp) (k1.trans k2)

end Harness.Sha2.ThashVals24
