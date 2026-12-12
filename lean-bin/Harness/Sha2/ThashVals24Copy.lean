import Harness.Sha2.ThashVals24Base
import Harness.Sha2.SkBlocks24Body
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals24
open Harness.Sha2.Kg24 Harness.Adrs
arm64_proof_prelude

theorem mc_one (hmc : MemcpyOk) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hbs : bs.length = 3264) (k : Nat) (hk : k < 51) (s : State) (sp bp ret : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = sp + BitVec.ofNat 64 (38 + 24 * k))
    (hx1 : s.readReg64 .x1 = bp + BitVec.ofNat 64 (64 * k + 22))
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 24)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf (((sp + 16#64) ↦ₛ (ac ++ vpre bs (k + 1))) ∗
        ((sp + BitVec.ofNat 64 (38 + 24 * (k + 1))) ↦ₛ List.replicate (2282 - 24 * (k + 1)) 0#8) ∗
        (bp ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((sp + 16#64) ↦ₛ (ac ++ vpre bs k)) ∗
        ((sp + BitVec.ofNat 64 (38 + 24 * k)) ↦ₛ List.replicate (2282 - 24 * k) 0#8) ∗
        (bp ↦ₛ bs) ∗ F) post := by
  have hz : List.replicate (2282 - 24 * k) (0#8) =
      List.replicate 24 0#8 ++ List.replicate (2282 - 24 * (k + 1)) 0#8 := by
    rw [← List.replicate_add]; congr 1; omega
  have hvl : (val bs k).length = 24 := val_length bs hbs k hk
  have hbp : (bp ↦ₛ bs) = (bp ↦ₛ bs.take (64 * k + 22)) ∗
      ((bp + BitVec.ofNat 64 (64 * k + 22)) ↦ₛ val bs k) ∗
      ((bp + BitVec.ofNat 64 (64 * k + 22) + 24#64) ↦ₛ (bs.drop (64 * k + 22)).drop 24) := by
    have hb : bs = bs.take (64 * k + 22) ++ (val bs k ++ (bs.drop (64 * k + 22)).drop 24) := by
      rw [val_eq]; simp only [List.take_append_drop]
    conv => lhs; rw [hb]
    have htl : (bs.take (64 * k + 22)).length = 64 * k + 22 := by simp [hbs]; omega
    rw [pointsToBytes_append, pointsToBytes_append, htl, hvl]
  have hD : sp + BitVec.ofNat 64 (38 + 24 * k) + 24#64 = sp + BitVec.ofNat 64 (38 + 24 * (k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hA : sp + 16#64 + BitVec.ofNat 64 (ac ++ vpre bs k).length = sp + BitVec.ofNat 64 (38 + 24 * k) := by
    rw [List.length_append, hac, vpre_length bs hbs k (by omega), BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hz, pointsToBytes_append (sp + BitVec.ofNat 64 (38 + 24 * k)), List.length_replicate, hbp, hD]
  refine Harness.Sha2.Sched.pre_eq (P' := ((sp + BitVec.ofNat 64 (38 + 24 * k)) ↦ₛ List.replicate 24 0#8) ∗
      ((bp + BitVec.ofNat 64 (64 * k + 22)) ↦ₛ val bs k) ∗
      (((sp + 16#64) ↦ₛ (ac ++ vpre bs k)) ∗
        ((sp + BitVec.ofNat 64 (38 + 24 * (k + 1))) ↦ₛ List.replicate (2282 - 24 * (k + 1)) 0#8) ∗
        (bp ↦ₛ bs.take (64 * k + 22)) ∗
        ((bp + BitVec.ofNat 64 (64 * k + 22) + 24#64) ↦ₛ (bs.drop (64 * k + 22)).drop 24) ∗ F))
    (by ac_rfl) ?_
  refine SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion _ _)) ?_
  rw [List.length_replicate]
  refine Harness.Sha2.SkBlocks24.call_memcpy24 hmc s _ _ (val bs k) hvl _ ret target post hpc hrun hal hlr hx0 hx1 hx2 ?_
  intro sf hpc' hrun' hal' hsp' hcs _
  refine Harness.Sha2.Sched.pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
  rw [vpre_succ, ← List.append_assoc, pointsToBytes_append, hA, hbp]
  ac_rfl


end Harness.Sha2.ThashVals24
