import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Loop
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Chain24Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem callBatch (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (g : Good d 24) (sp : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21fa00#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hs : s.sp = sp)
    (lr : s.readReg64 .lr = 0x21ea64#64)
    (x0 : s.readReg64 (.gpr 0#5) = (d.ctx + 64#64))
    (x1 : s.readReg64 (.gpr 1#5) = (sp + 240#64))
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k)
    (x3 : s.readReg64 (.gpr 3#5) = (sp + 2480#64))
    (x4 : s.readReg64 (.gpr 4#5) = 35#64)
    (x5 : s.readReg64 (.gpr 5#5) = (sp + 2620#64))
    (x6 : s.readReg64 (.gpr 6#5) = 35#64)
    (next : ∀ t : State, t.pc = 0x21ea64#64 → t.status = .Running → t.spAligned = true → t.sp = sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
      (((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((sp + 240#64) ↦ₛ output d) ∗
       ((sp + 2480#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((sp + 2620#64) ↦ₛ enc32 (d.padded 1)) ∗
       KTab ∗
       stackFrameAt sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((sp + 240#64) ↦ₛ batch d d.k) ∗
       ((sp + 2480#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((sp + 2620#64) ↦ₛ enc32 (d.padded 1)) ∗
       KTab ∗
       stackFrameAt sp 800 ∗ F) post := by
  have hk := g.km
  refine SepWP.call_subroutine_frame (Chain24.chain_with false false hms hmc)
    (x := ((d.ctx + 64#64), seedSt d.pk, (sp + 240#64), batch d d.k, d.k,
        (sp + 2480#64), d.padded 0, (sp + 2620#64), d.padded 1)) (F := F)
    hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Chain24.chainWith,Chain24.bounds,Bool.false_eq_true,↓reduceIte]
    rw [sepConj_assoc,satisfies_pure_sepConj,hs,g.padded_length,g.padded_length]
    refine ⟨⟨x0,x1,x2,x3,x4,x5,x6,seedSt_length _,batch_length g _ (by omega),
      hk,hk,by omega,by decide,by decide⟩,by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Chain24.chainWith,satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Chain24.chainWith,satisfies_pure_sepConj] at h
    exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    simp only [Chain24.chainWith,Chain24.bounds,Bool.false_eq_true,↓reduceIte,hs,apply_batch g,sepConj_assoc]
    exact next t tp tr ta (ts.trans hs) ct

set_option maxHeartbeats 16000000 in
theorem chain (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk)
    (g : Good d 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21ea38#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (next : ∀ t : State, t.pc = 0x21ea64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = (s.sp + 240#64) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 240#64) ↦ₛ output d) ∗
       ((s.sp + 2480#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2620#64) ↦ₛ enc32 (d.padded 1)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 240#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 2480#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2620#64) ↦ₛ enc32 (d.padded 1)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have hcode := fpk24_hasCode
  wp_sym_steps 11
  refine Harness.Sha2.Sched.pre_eq ?_ (callBatch _ d hms hmc g s.sp (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       F)
    target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.2.1]
  · simp only [wp_norm,ct.2.2.2.2.2.2.1,x25]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.1]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

end Harness.Sha2.Fpk24
