import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Apply
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000 in
theorem clearNext (hms : MemsetOk) (s : State) (j : Nat) (hj : j < 128)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222910#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (24*j))
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 9440#64))
    (next : ∀ t : State, t.pc = (if j+1 = 128 then 0x22292c#64 else 0x222910#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (24*(j+1)) → KeepRegsV [19#5, 21#5, 24#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 9440#64 + BitVec.ofNat 64 (24*j)) ↦ₛ List.replicate 24 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 9440#64 + BitVec.ofNat 64 (24*j)) 24 ∗ F) post := by
  have hcode := fBatch24_hasCode
  wp_sym_steps 4
  refine call_memset hms _ (s.sp + 9440#64 + BitVec.ofNat 64 (24*j)) 0#8 24 (by decide) F 0x222920#64
    target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu _
  have u20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (24*j) := by simp only [wp_norm,cu.2.1,x20]
  have incr : BitVec.ofNat 64 (24*j) + 24#64 = BitVec.ofNat 64 (24*(j+1)) := by
    rw [Nat.mul_succ,BitVec.ofNat_add]
  have test : BitVec.ofNat 64 (24*(j+1)) = 3072#64 ↔ j+1=128 := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,show (3072#64).toNat = 3072 from rfl];omega
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,test]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp only [wp_norm,us]
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · simp only [wp_norm,cu.1]
      · simp only [wp_norm,cu.2.2.1]
      · simp only [wp_norm,cu.2.2.2.2.2.1]
      · simp only [wp_norm,cu.2.2.2.2.2.2.2.2.2.1]
    · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

set_option maxHeartbeats 12000000 in
theorem clearAll (hms : MemsetOk) (l : Nat) :
    ∀ (s : State) (j : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j + l = 128 → s.pc = (if j = 128 then 0x22292c#64 else 0x222910#64) → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (24*j) →
      s.readReg64 (.gpr 21#5) = (s.sp + 9440#64) →
    (∀ t : State, t.pc = 0x22292c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 21#5, 24#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 9440#64 + BitVec.ofNat 64 (24*j)) ↦ₛ List.replicate (24*l) 0#8) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 9440#64 + BitVec.ofNat 64 (24*j)) (24*l) ∗ F) post := by
  induction l with
  | zero =>
    intro s j F target post hj hp hr ha _ _ next
    obtain rfl : j = 128 := by omega
    simp only [Nat.mul_zero,List.replicate_zero,memRegion_zero,pointsToBytes_nil] at next ⊢
    exact next s hp hr ha rfl ⟨fun _ _ => rfl,trivial,rfl⟩
  | succ l ih =>
    intro s j F target post hj hp hr ha x20 x21 next
    rw [ite_eq_right (by omega : j ≠ 128)] at hp
    have delta : (s.sp + 9440#64 + BitVec.ofNat 64 (24*j)) + BitVec.ofNat 64 24 = (s.sp + 9440#64 + BitVec.ofNat 64 (24*(j+1))) := by
      rw [BitVec.add_assoc (s.sp + 9440#64),← BitVec.ofNat_add,Nat.mul_succ]
    rw [show 24*(l+1) = 24+24*l by omega] at next ⊢
    rw [memRegion_split' (b := (s.sp + 9440#64 + BitVec.ofNat 64 (24*j))) (N := 24+24*l) (n := 24) (k := 24*l) (b' := (s.sp + 9440#64 + BitVec.ofNat 64 (24*(j+1)))) rfl delta.symm (by omega)]
    rw [sepConj_assoc]
    refine clearNext hms s j (by omega) _ target post hp hr ha x20 x21 ?_
    intro u up ur ua us u20 cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih u (j+1) (((s.sp + 9440#64 + BitVec.ofNat 64 (24*j)) ↦ₛ List.replicate 24 0#8) ∗ F) target post (by omega)
      up ur ua u20 (by rw [us];exact ((cu.1 21#5 (by decide)).trans x21)) ?_)
    · rw [us];ac_rfl
    intro t tp tr ta ts ct
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (cu.trans ct))
    rw [us,pointsToBytes_replicate_split,delta]
    ac_rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem valueSpace (s : State) (d : Info) (hms : MemsetOk) (m : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222904#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = 3#64)
    (x24 : s.readReg64 (.gpr 24#5) = d.seed)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m)
    (next : ∀ t : State, t.pc = 0x22292c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = 3#64 →
      t.readReg64 (.gpr 21#5) = (s.sp + 9440#64) →
      t.readReg64 (.gpr 24#5) = d.seed →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 9440#64) ↦ₛ List.replicate 3072 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 9440#64) 3072 ∗ F) post := by
  have hcode := fBatch24_hasCode
  wp_sym_steps 3
  refine Harness.Sha2.Sched.pre_eq ?_ (clearAll hms 128 _ 0 F target post rfl ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Nat.reduceMul]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Nat.reduceMul]
  · rw [ct.1 19#5 (by decide)];simp only [wp_norm,x19]
  · rw [ct.1 21#5 (by decide)];simp only [wp_norm]
  · rw [ct.1 24#5 (by decide)];simp only [wp_norm,x24]
  · rw [ct.1 28#5 (by decide)];simp only [wp_norm,x28]
  · simpa only [wp_norm] using ct.2.2

end Harness.Sha2.FBatch24
