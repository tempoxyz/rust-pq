import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Loop
import Harness.Sha2.Chain24Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem callBatch (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (sp ret : BitVec 64) (a m : Nat) (hm : m ≤ 128)
    (f k : Nat → List (BitVec 8)) (hf : ∀ i, (f i).length = 64)
    (out : chainOut (seedSt d.pk) (rows f a m) (lanes a 0 m) (lanes a 1 m) m = rows k a m)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21fa00#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hs : s.sp = sp)
    (lr : s.readReg64 .lr = ret)
    (x0 : s.readReg64 (.gpr 0#5) = (d.seed + 64#64))
    (x1 : s.readReg64 (.gpr 1#5) = (sp + 224#64))
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 m)
    (x3 : s.readReg64 (.gpr 3#5) = (sp + 8416#64))
    (x4 : s.readReg64 (.gpr 4#5) = 128#64)
    (x5 : s.readReg64 (.gpr 5#5) = (sp + 8928#64))
    (x6 : s.readReg64 (.gpr 6#5) = 128#64)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true → t.sp = sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
      (((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((sp + 224#64) ↦ₛ rows (k) a m) ∗
       ((sp + 8416#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((sp + 8928#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((sp + 224#64) ↦ₛ rows (f) a m) ∗
       ((sp + 8416#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((sp + 8928#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt sp 800 ∗ F) post := by
  refine SepWP.call_subroutine_frame (Chain24.chain_with false false hms hmc)
    (x := ((d.seed + 64#64), seedSt d.pk, (sp + 224#64), rows f a m, m,
        (sp + 8416#64), lanes a 0 m, (sp + 8928#64), lanes a 1 m)) (F := F)
    hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R hR
    simp only [Chain24.chainWith,Chain24.bounds,Bool.false_eq_true,↓reduceIte]
    rw [sepConj_assoc,satisfies_pure_sepConj,hs,lenL _ _ _ hm,lenL _ _ _ hm]
    refine ⟨⟨x0,x1,x2,x3,x4,x5,x6,seedSt_length _,lengthRows _ _ hf _ _,
      hm,hm,by omega,by decide,by decide⟩,by simpa only [sepConj_assoc] using hR⟩
  · intro R' sf _ h
    simp only [Chain24.chainWith,satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Chain24.chainWith,satisfies_pure_sepConj] at h
    exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    simp only [Chain24.chainWith,Chain24.bounds,Bool.false_eq_true,↓reduceIte,hs,out,sepConj_assoc]
    exact next t tp tr ta (ts.trans hs) ct

end Harness.Sha2.FBatch24
