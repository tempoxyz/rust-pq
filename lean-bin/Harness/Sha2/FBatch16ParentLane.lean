import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentPair
import Harness.Sha2.FBatch16ParentTail
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

theorem pack (s : State) (d : Info) (h a j : Nat) :
    ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ msg d h (a+j)) =
      ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 3#32 (h+1) (a+j)).compress) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ node d h (2*(a+j))) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) ↦ₛ node d h (2*(a+j)+1)) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 55#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 56#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 57#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 58#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 59#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 60#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 61#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 176#8) := by
  simp only [msg,pairBlk,List.append_assoc]
  rw [pointsToBytes_append,pointsToBytes_append,pointsToBytes_append,adrs_compress_length,
    node_len,node_len,show List.replicate 7 0#8 = [0#8,0#8,0#8,0#8,0#8,0#8,0#8] from rfl]
  simp only [List.cons_append,List.nil_append,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]

set_option maxHeartbeats 16000000 in
theorem oneParent (s : State) (d : Info) (h a m j : Nat) (hmc : MemcpyOk) (prev last : BitVec 32) (hj : j < m) (hm : m ≤ 64) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Inner s a m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x21bcb8#64 else 0x21bb8c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Inner t a m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + BitVec.ofNat 64 (9456+32*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j+16)) ↦ₛ node d h (2*(a+j)+1)) ∗
       Pad s.sp d h ∗
       ((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+0)) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+1)) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ msg d h (a+j)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + BitVec.ofNat 64 (9456+32*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j+16)) ↦ₛ node d h (2*(a+j)+1)) ∗
       Pad s.sp d h ∗
       ((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ prev) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ last) ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*j)) 64 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (copyPair s d h a m j hmc hj lim
    (((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ prev) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ last) ∗
       memRegion ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 54#64) 10 ∗ F) target post hpc hrun hal r ?_)
  · rw [memRegion_split' (b := (s.sp + 240#64 + BitVec.ofNat 64 (64*j))) (N := 64) (n := 22) (k := 42)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64)) (N := 42) (n := 16) (k := 26)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64)) (N := 26) (n := 16) (k := 10)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 54#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide)]
    frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (writeTail u a m j prev last hj hm lim
    (Pad s.sp d h ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j+16)) ↦ₛ node d h (2*(a+j)+1)) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 3#32 (h+1) (a+j)).compress) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ node d h (2*(a+j))) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) ↦ₛ node d h (2*(a+j)+1)) ∗ F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us,pack];frame_perm

end Reduce

end Harness.Sha2.FBatch16
