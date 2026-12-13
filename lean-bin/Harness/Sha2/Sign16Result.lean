import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Blend
import Harness.Sha2.Sign16Return
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignRegs
import Harness.Shake.Sign16Epi
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 22000 in
set_option maxHeartbeats 27000000 in
theorem assemble (hmc : MemcpyOk) (s : State) (out : BitVec 64) (r fs ht : List (BitVec 8)) (fp ptr : BitVec 64)
    (hr : r.length = 16) (hfs : 16 ≤ fs.length) (hht : 0 < ht.length)
    (hsize : (r ++ fs ++ ht).length < 65536) (lo : Nat) (hf : lo+200000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x214f74#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs.length)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ht.length)
    (x29 : s.readReg64 (.gpr 29#5) = ptr)
    (x24 : s.readReg64 (.gpr 24#5) = fp)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (next : ∀ (t : State) (C pos : Nat) (J0 : SepProp),
      (r ++ fs ++ ht).length ≤ C → pos+C ≤ 0x1000000 →
      t.pc = 0x215020#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((r ++ fs ++ ht).length)) ∗
       (newPtr1 pos ↦ₛ (r ++ fs ++ ht)) ∗
       J0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 312#64) ↦ₛ r) ∗
       (fp ↦ₛ fs) ∗
       (ptr ↦ₛ ht) ∗
       memRegion (s.sp + 4848#64) 24 ∗
       stackFrameAt s.sp 112 ∗
       HeapAt lo ∗
       memRegion out 24 ∗ F) post := by
  simp only [List.length_append,hr] at hsize
  let D := 16+fs.length
  let pos := lo+16+D
  let C := rnc1 D ht.length D
  have cost : D+ht.length ≤ C ∧ C ≤ 2*D + ht.length + 8 := Shake.Sign16.rnc1_h D ht.length
  have fit : pos+C ≤ 0x1000000 := by unfold pos D at *;omega
  have plen : (r ++ fs).length = D := by rw [List.length_append,hr]
  have cg : rnc1 16 fs.length 16 = D := Shake.Sign16.rnc1_f _ hfs
  refine Harness.Sha2.Sched.pre_eq ?_ (appendRandom hmc s r hr lo (by omega)
    ((fp ↦ₛ fs) ∗
       (ptr ↦ₛ ht) ∗
       memRegion out 24 ∗ F)
    target post hpc hrun hal ?_)
  · frame_perm
  intro a A pa ra aa sa al ka
  refine Harness.Sha2.Sched.pre_eq ?_ (appendFors hmc a (newPtr1 lo) fp r fs
    0 16 16 fs.length (lo+16) hr rfl rfl (by omega) (by omega) rfl
    (by rw [cg];unfold D;omega)
    ((ptr ↦ₛ ht) ∗
       memRegion out 24 ∗
       A ∗ F) target post pa ra aa al ((ka.1 23#5 (by decide)).trans x23) ((ka.1 24#5 (by decide)).trans x24) ?_)
  · rw [sa];frame_perm
  intro b B pb rb ab sb bl bc kb
  rw [cg] at bc ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (appendHt hmc b (newPtr1 (lo+16)) ptr (r ++ fs) ht
    16 fs.length D ht.length pos plen rfl rfl hht (by omega) fit
    (memRegion out 24 ∗
       B ∗
       A ∗ F) target post pb rb ab bl bc (((kb.1 23#5 (by decide)).trans (ka.1 23#5 (by decide))).trans x23) (((kb.1 28#5 (by decide)).trans (ka.1 28#5 (by decide))).trans x28) (((kb.1 29#5 (by decide)).trans (ka.1 29#5 (by decide))).trans x29) ?_)
  · rw [sb,sa];frame_perm
  intro c J pc rc ac sc cl kc
  refine Harness.Sha2.Sched.pre_eq ?_ (moveOut c out (newPtr1 pos) C D ht.length
    ((newPtr1 pos ↦ₛ (r ++ fs ++ ht)) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 D) ∗
       HeapAt (pos+C) ∗
       J ∗ B ∗ A ∗ F) target post pc rc ac cl
    ((((kc.1 28#5 (by decide)).trans (kb.1 28#5 (by decide))).trans (ka.1 28#5 (by decide))).trans x28) ((((kc.1 22#5 (by decide)).trans (kb.1 22#5 (by decide))).trans (ka.1 22#5 (by decide))).trans x22) ?_)
  · rw [sc,sb,sa];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t C pos
    (((s.sp + 4848#64) ↦₆₄ BitVec.ofNat 64 C) ∗
       ((s.sp + 4856#64) ↦₆₄ newPtr1 pos) ∗
       ((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 D) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt (pos+C) ∗
       J ∗
       B ∗
       A)
    (by rw [List.length_append,plen];exact cost.1) fit tp tr ta (ts.trans (sc.trans (sb.trans sa)))
    (ct.trans (kc.2.2.trans (kb.2.2.trans ka.2.2))))
  rw [sc,sb,sa,List.length_append,plen];frame_perm

end Harness.Sha2.Sign16
