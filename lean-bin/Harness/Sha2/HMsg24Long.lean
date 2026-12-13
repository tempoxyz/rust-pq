import Harness.Sha2.HMsg24Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg24Arrange
import Harness.Sha2.HMsg24Compress
import Harness.Sha2.HMsg24Finalize
import Harness.Sha2.Release
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem long (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (off : Nat)
    (hr : r.length = 24) (hs : seed.length = 24) (hk : root.length = 24)
    (hl : 56 ≤ msg.length) (hhi : msg.length < 2^32) (hf : off+2048 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d5c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = pr)
    (x26 : s.readReg64 (.gpr 26#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (next : ∀ t : State, t.pc = 0x21d708#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 112#64) 128 ∗
       memRegion (s.sp + 240#64) 64 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       ((s.sp + 48#64) ↦ₛ Spec.sha512 (r ++ seed ++ root ++ msg)) ∗
       Buf.spent off 2048 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 112#64) 128 ∗
       memRegion (s.sp + 240#64) 64 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       memRegion (s.sp + 48#64) 64 ∗
       HeapAt off ∗ F) post := by
  have hb : (r ++ seed ++ root ++ msg.take 56).length = 128 := by
    simp only [List.length_append,List.length_take,Nat.min_eq_left hl,hr,hs,hk]
  have hc : (Spec.SHA512.compress Spec.SHA512.H0 (r ++ seed ++ root ++ msg.take 56)).length = 8 := SF.compress_length _ _
  refine Harness.Sha2.Sched.pre_eq ?_ (assemble s hmc pr ps pk pm r seed root msg hr hs hk hl
    (memRegion (s.sp + 240#64) 64 ∗
     memRegion (s.sp + 48#64) 64 ∗
     C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     stackFrameAt s.sp 1648 ∗
     HeapAt off ∗
     F) target post hpc hrun hal x27 x26 x25 x23 ?_)
  · frame_perm
  intro b bp br ba bs kb
  refine Harness.Sha2.Sched.pre_eq ?_ (compress b hms hmc (r ++ seed ++ root ++ msg.take 56) hb
    (memRegion (s.sp + 48#64) 64 ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
     HeapAt off ∗
     stackFrameAt (s.sp - 1376#64) 272 ∗
     F)
    target post bp br ba ?_)
  · rw [bs,show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 1376 272];frame_perm
  intro u up ur ua us ku
  have us0 := us.trans bs
  have ku0 := kb.trans ku
  refine Harness.Sha2.Sched.pre_eq ?_ (finalize u hms hmc pm msg off (Spec.SHA512.compress Spec.SHA512.H0 (r ++ seed ++ root ++ msg.take 56)) hc hl hhi hf
    (((s.sp + 112#64) ↦ₛ (r ++ seed ++ root ++ msg.take 56)) ∗
     C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
     (pk ↦ₛ root) ∗
     F)
    target post up ur ua ((ku0.1 22#5 (by decide)).trans x22) ((ku0.1 23#5 (by decide)).trans x23) ?_)
  · rw [us0,bs,show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 1376 272];frame_perm
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us0) ((KeepRegsV.mono (rs' := [19#5, 20#5, 24#5]) (by decide) ku0).trans kt))
  rw [us0,inner_ref r seed root msg hr hs hk hl]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 112#64)) hb) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 240#64)) (SF.enc64_len8 _ hc)) ?_
  have hp : SF.HeapPost off ⊢ Buf.spent off 2048 := by
    refine Entails.sepExists_elim fun hi => Entails.pure_left fun ⟨a,b⟩ => ?_
    exact Buf.mark a (by omega) (by omega)
  refine Mgf.ent1 (by sep_focus) hp ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg24
