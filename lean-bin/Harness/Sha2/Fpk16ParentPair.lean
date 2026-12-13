import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentAddress
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks16
arm64_proof_prelude


namespace Path

theorem order (s : State) (d : Args) (j i : Nat) :
    ((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) ↦ₛ auth d i j) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) =
      ((if atIndex d i j % 2 = 1 then (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) else (s.sp + BitVec.ofNat 64 (3064+16*i))) ↦ₛ lhs d j i) ∗
       ((if atIndex d i j % 2 = 1 then (s.sp + BitVec.ofNat 64 (3064+16*i)) else (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j))) ↦ₛ rhs d j i) := by
  by_cases h : atIndex d i j % 2 = 1 <;> simp only [lhs,rhs,h,ite_true,ite_false] <;> try ac_rfl

theorem savedPlace {s t : State} {d : Args} {j i : Nat} (r : Place s d j i)
    (e : CalleeSavedPreserved s t) (ts : t.sp = s.sp) : Place t d j i := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x27, x28, x29⟩ := r
  unfold Place
  rw [ts]
  exact ⟨(e.1.trans x19),(e.2.1.trans x20),(e.2.2.1.trans x21),(e.2.2.2.1.trans x22),(e.2.2.2.2.1.trans x23),(e.2.2.2.2.2.1.trans x24),(e.2.2.2.2.2.2.1.trans x25),(e.2.2.2.2.2.2.2.2.1.trans x27),(e.2.2.2.2.2.2.2.2.2.1.trans x28),(e.2.2.2.2.2.2.2.2.2.2.1.trans x29)⟩


set_option maxHeartbeats 25000000 in
theorem bothCopies (s : State) (d : Args) (hmc : MemcpyOk) (j i : Nat)
    (g : Good d 16) (hj : j < d.a) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64))
    (x1 : s.readReg64 (.gpr 1#5) = (if atIndex d i j % 2 = 1 then (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) else (s.sp + BitVec.ofNat 64 (3064+16*i))))
    (x2 : s.readReg64 (.gpr 2#5) = 16#64)
    (x26 : s.readReg64 (.gpr 26#5) = (if atIndex d i j % 2 = 1 then (s.sp + BitVec.ofNat 64 (3064+16*i)) else (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j))))
    (lr : s.readReg64 .lr = 0x216ec4#64) (r : Place s d j i)
    (next : ∀ t : State, t.pc = 0x216ed4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Place t d j i → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) ↦ₛ auth d i j) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) ↦ₛ lhs d j i) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) ↦ₛ rhs d j i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) ↦ₛ auth d i j) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) 16 ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) 16 ∗ F) post := by
  have len := lenPair g hj i hi
  rw [← sepConj_assoc,order] at next ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy16 hmc s ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64)
    (if atIndex d i j % 2 = 1 then (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) else (s.sp + BitVec.ofNat 64 (3064+16*i))) (lhs d j i) len.1 (((if atIndex d i j % 2 = 1 then (s.sp + BitVec.ofNat 64 (3064+16*i)) else (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j))) ↦ₛ rhs d j i) ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) 16 ∗
       F)
    0x216ec4#64 target post hpc hrun hal lr x0 x1 x2 ?_)
  · frame_perm
  intro u up ur ua us cu _
  have ru := savedPlace r cu us
  have u26 := (cu.2.2.2.2.2.2.2.1.trans x26)
  have u28 := cu.2.2.2.2.2.2.2.2.2.1.trans r.2.2.2.2.2.2.2.2.1
  have hcode := fpk16_hasCode
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy16 hmc _ ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64)
    (if atIndex d i j % 2 = 1 then (s.sp + BitVec.ofNat 64 (3064+16*i)) else (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j))) (rhs d j i) len.2 (((if atIndex d i j % 2 = 1 then (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) else (s.sp + BitVec.ofNat 64 (3064+16*i))) ↦ₛ lhs d j i) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) ↦ₛ lhs d j i) ∗
       F)
    0x216ed4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm,u28]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta hsp ct _
  have ts : t.sp = s.sp := by simp only [wp_norm,hsp,us]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_)
  · frame_perm
  · apply savedPlace r _ ts
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [wp_norm] using (ct.1.trans (cu.1))
    · simpa only [wp_norm] using (ct.2.1.trans (cu.2.1))
    · simpa only [wp_norm] using (ct.2.2.1.trans (cu.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.1.trans (cu.2.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.2.1.trans (cu.2.2.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.2.2.1.trans (cu.2.2.2.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.2.2.2.1.trans (cu.2.2.2.2.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.2.2.2.2.1.trans (cu.2.2.2.2.2.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.2.2.2.2.2.1.trans (cu.2.2.2.2.2.2.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.2.2.2.2.2.2.1.trans (cu.2.2.2.2.2.2.2.2.2.1))
    · simpa only [wp_norm] using (ct.2.2.2.2.2.2.2.2.2.2.1.trans (cu.2.2.2.2.2.2.2.2.2.2.1))
    · have eq : calleeSavedVRegs t = calleeSavedVRegs u := by simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2
      exact eq.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2
  · have eq : calleeSavedVRegs t = calleeSavedVRegs u := by simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2
    exact eq.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

set_option maxHeartbeats 16000000 in
theorem pair (s : State) (d : Args) (hmc : MemcpyOk) (j i : Nat)
    (g : Good d 16) (hj : j < d.a) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216dc8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (tree : BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree) (r : Lane s d j i)
    (next : ∀ t : State, t.pc = 0x216ed4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Place t d j i → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d j ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ (addr d j i).compress) ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) ↦ₛ auth d i j) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) ↦ₛ lhs d j i) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) ↦ₛ rhs d j i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d j ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*i)) 22 ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) ↦ₛ auth d i j) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) 16 ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) 16 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (asBytes s d j i g hj hi
    (((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) ↦ₛ auth d i j) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) 16 ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) 16 ∗
       F) target post hpc hrun hal tree r ?_)
  · try ac_rfl
  intro u up ur ua us lr u0 u1 u2 u26 ru cu
  rw [← us] at u0 u1 u26
  refine Harness.Sha2.Sched.pre_eq ?_ (bothCopies u d hmc j i g hj hi
    (Pad s.sp d j ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ (addr d j i).compress) ∗
       F) target post up ur ua u0 u1 u2 u26 lr ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt (ct.trans cu))
  frame_perm

end Path

end Harness.Sha2.Fpk16
