import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Math
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.SkBlocks24Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SkBlocks24
arm64_proof_prelude

/-- The gather is unrolled. Each entry gives a full small-step proof of
    the call, the comparison and both continuations for this lane. -/
def Pull (s : State) (d : Args)  : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 2760#64) ∧
  s.readReg64 (.gpr 20#5) = (s.sp + 240#64) ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k

def Move (i : Nat) (pc cont out : BitVec 64) : Prop :=
  ∀ (d : Args) (_ : Good d 24) (_ : i < d.k) (_ : MemcpyOk) (s : State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true → Pull s d →
    (∀ t : State, t.pc = (if i+1 = d.k then out else cont) → t.status = .Running →
      t.spAligned = true → t.sp = s.sp → Pull t d → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + BitVec.ofNat 64 (2760+24*i)) ↦ₛ leaf d i) ∗
       ((s.sp + BitVec.ofNat 64 (240+64*i+22)) ↦ₛ leaf d i) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + BitVec.ofNat 64 (2760+24*i)) 24 ∗
       ((s.sp + BitVec.ofNat 64 (240+64*i+22)) ↦ₛ leaf d i) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗ F) post

set_option hygiene false in
macro "gather24_at " i:num " steps " cnt:num  " retto " pc:term " check " k:num : tactic => `(tactic| (
  intro d g hi hmc s F target post hpc hrun hal r next
  have hcode := fpk24_hasCode
  have hk := g.km
  obtain ⟨x19, x20, x25, x28⟩ := r

  wp_sym_steps $cnt
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy24 hmc _ (s.sp + BitVec.ofNat 64 (2760+24*$i)) (s.sp + BitVec.ofNat 64 (240+64*$i+22)) (leaf d $i) (leaf_length _ _)
     (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       F) $pc target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu _
  have uS : u.sp = s.sp := by simp only [wp_norm,us]
  have u19 : u.readReg64 (.gpr 19#5) = (s.sp + 2760#64) := by simp [wp_norm,cu.1,x19]
  have u20 : u.readReg64 (.gpr 20#5) = (s.sp + 240#64) := by simp [wp_norm,cu.2.1,x20]
  have u25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a := by simp [wp_norm,cu.2.2.2.2.2.2.1,x25]
  have u28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k := by simp [wp_norm,cu.2.2.2.2.2.2.2.2.2.1,x28]
  wp_sym_steps $k
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm,Shake.Fpk16.tr64,Shake.Fpk24.w32_of d.k (by omega)]
    first | omega | (simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNatLT]; split <;> split <;> first | rfl | omega)
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm,uS]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,uS,u19,u20,u25,u28]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2))

theorem mv1 : Move 1 0x21eb68#64 0x21eb84#64 0x21e0d0#64 := by gather24_at 1 steps 4 retto 0x21eb78#64 check 3
theorem mv2 : Move 2 0x21eb84#64 0x21eba4#64 0x21e0d0#64 := by gather24_at 2 steps 5 retto 0x21eb98#64 check 3
theorem mv3 : Move 3 0x21eba4#64 0x21ebc0#64 0x21e0d0#64 := by gather24_at 3 steps 4 retto 0x21ebb4#64 check 3
theorem mv4 : Move 4 0x21ebc0#64 0x21ebe0#64 0x21e0d0#64 := by gather24_at 4 steps 5 retto 0x21ebd4#64 check 3
theorem mv5 : Move 5 0x21ebe0#64 0x21ebfc#64 0x21e0d0#64 := by gather24_at 5 steps 4 retto 0x21ebf0#64 check 3
theorem mv6 : Move 6 0x21ebfc#64 0x21ec1c#64 0x21e0d0#64 := by gather24_at 6 steps 5 retto 0x21ec10#64 check 3
theorem mv7 : Move 7 0x21ec1c#64 0x21ec38#64 0x21e0d0#64 := by gather24_at 7 steps 4 retto 0x21ec2c#64 check 3
theorem mv8 : Move 8 0x21ec38#64 0x21ec58#64 0x21e0d0#64 := by gather24_at 8 steps 5 retto 0x21ec4c#64 check 3
theorem mv9 : Move 9 0x21ec58#64 0x21ec74#64 0x21e0d0#64 := by gather24_at 9 steps 4 retto 0x21ec68#64 check 3
theorem mv10 : Move 10 0x21ec74#64 0x21ec94#64 0x21e0d0#64 := by gather24_at 10 steps 5 retto 0x21ec88#64 check 3
theorem mv11 : Move 11 0x21ec94#64 0x21ecb0#64 0x21e0d0#64 := by gather24_at 11 steps 4 retto 0x21eca4#64 check 3
theorem mv12 : Move 12 0x21ecb0#64 0x21ecd0#64 0x21e0d0#64 := by gather24_at 12 steps 5 retto 0x21ecc4#64 check 3
theorem mv13 : Move 13 0x21ecd0#64 0x21ecec#64 0x21e0d0#64 := by gather24_at 13 steps 4 retto 0x21ece0#64 check 3
theorem mv14 : Move 14 0x21ecec#64 0x21ed0c#64 0x21e0d0#64 := by gather24_at 14 steps 5 retto 0x21ed00#64 check 3
theorem mv15 : Move 15 0x21ed0c#64 0x21ed28#64 0x21e0d0#64 := by gather24_at 15 steps 4 retto 0x21ed1c#64 check 3
theorem mv16 : Move 16 0x21ed28#64 0x21ed48#64 0x21e0d0#64 := by gather24_at 16 steps 5 retto 0x21ed3c#64 check 3
theorem mv17 : Move 17 0x21ed48#64 0x21ed64#64 0x21e0d0#64 := by gather24_at 17 steps 4 retto 0x21ed58#64 check 3
theorem mv18 : Move 18 0x21ed64#64 0x21ed84#64 0x21e0d0#64 := by gather24_at 18 steps 5 retto 0x21ed78#64 check 3
theorem mv19 : Move 19 0x21ed84#64 0x21eda0#64 0x21e0d0#64 := by gather24_at 19 steps 4 retto 0x21ed94#64 check 3
theorem mv20 : Move 20 0x21eda0#64 0x21edc0#64 0x21e0d0#64 := by gather24_at 20 steps 5 retto 0x21edb4#64 check 3
theorem mv21 : Move 21 0x21edc0#64 0x21eddc#64 0x21e0d0#64 := by gather24_at 21 steps 4 retto 0x21edd0#64 check 3
theorem mv22 : Move 22 0x21eddc#64 0x21edfc#64 0x21e0d0#64 := by gather24_at 22 steps 5 retto 0x21edf0#64 check 3
theorem mv23 : Move 23 0x21edfc#64 0x21ee18#64 0x21e0d0#64 := by gather24_at 23 steps 4 retto 0x21ee0c#64 check 3
theorem mv24 : Move 24 0x21ee18#64 0x21ee38#64 0x21e0d0#64 := by gather24_at 24 steps 5 retto 0x21ee2c#64 check 3
theorem mv25 : Move 25 0x21ee38#64 0x21ee54#64 0x21e0d0#64 := by gather24_at 25 steps 4 retto 0x21ee48#64 check 3
theorem mv26 : Move 26 0x21ee54#64 0x21ee74#64 0x21e0d0#64 := by gather24_at 26 steps 5 retto 0x21ee68#64 check 3
theorem mv27 : Move 27 0x21ee74#64 0x21ee90#64 0x21e0d0#64 := by gather24_at 27 steps 4 retto 0x21ee84#64 check 3
theorem mv28 : Move 28 0x21ee90#64 0x21eeb0#64 0x21e0d0#64 := by gather24_at 28 steps 5 retto 0x21eea4#64 check 3
theorem mv29 : Move 29 0x21eeb0#64 0x21eecc#64 0x21e0d0#64 := by gather24_at 29 steps 4 retto 0x21eec0#64 check 3
theorem mv30 : Move 30 0x21eecc#64 0x21eeec#64 0x21e0d0#64 := by gather24_at 30 steps 5 retto 0x21eee0#64 check 3
theorem mv31 : Move 31 0x21eeec#64 0x21ef08#64 0x21e0d0#64 := by gather24_at 31 steps 4 retto 0x21eefc#64 check 3
theorem mv32 : Move 32 0x21ef08#64 0x21ef28#64 0x21e0d0#64 := by gather24_at 32 steps 5 retto 0x21ef1c#64 check 3
theorem mv33 : Move 33 0x21ef28#64 0x21ef44#64 0x21e0d0#64 := by gather24_at 33 steps 4 retto 0x21ef38#64 check 3
theorem mv34 : Move 34 0x21ef44#64 0x21ef5c#64 0x21e0d0#64 := by gather24_at 34 steps 5 retto 0x21ef58#64 check 1

end Harness.Sha2.Fpk24
