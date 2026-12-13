import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentAddress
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

set_option maxHeartbeats 14000000 in
theorem copyPair (s : State) (d : Info) (h a m j : Nat) (hmc : MemcpyOk) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Inner s a m j)
    (next : ∀ t : State, t.pc = 0x21bc68#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Place t a m j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d h ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j+16)) ↦ₛ node d h (2*(a+j)+1)) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 3#32 (h+1) (a+j)).compress) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ node d h (2*(a+j))) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) ↦ₛ node d h (2*(a+j)+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d h ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j+16)) ↦ₛ node d h (2*(a+j)+1)) ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*j)) 22 ∗
       memRegion ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) 16 ∗
       memRegion ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) 16 ∗ F) post := by
  refine guardIndex s a m j hj lim _ target post hpc hrun hal r ?_
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (address u d h a m j
    (((s.sp + BitVec.ofNat 64 (9456+32*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j+16)) ↦ₛ node d h (2*(a+j)+1)) ∗ memRegion ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) 16 ∗
       memRegion ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) 16 ∗ F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro v vp vr vA vs vl v0 v1 v2 rv cv
  rw [us] at v0 v1
  refine Harness.Sha2.Sched.pre_eq ?_ (SF256.call_memcpy_n hmc v ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) (s.sp + BitVec.ofNat 64 (9456+32*j))
    (node d h (2*(a+j))) 16 (node_len ..) (by decide)
    (Pad s.sp d h ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 3#32 (h+1) (a+j)).compress) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j+16)) ↦ₛ node d h (2*(a+j)+1)) ∗
       memRegion ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) 16 ∗ F)
    0x21bc58#64 target post vp vr vA vl v0 v1 v2 ?_)
  · rw [us];frame_perm
  intro w wp wr wa ws cw _
  have rw' := savedPlace v w a m j rv ws cw
  refine secondChild w a m j _ target post wp wr wa rw' ?_
  intro y yp yr ya ys yl y0 y1 y2 ry cy
  rw [ws,vs,us] at y0 y1
  refine Harness.Sha2.Sched.pre_eq ?_ (SF256.call_memcpy_n hmc y ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) (s.sp + BitVec.ofNat 64 (9456+32*j+16))
    (node d h (2*(a+j)+1)) 16 (node_len ..) (by decide)
    (Pad s.sp d h ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 3#32 (h+1) (a+j)).compress) ∗
       ((s.sp + BitVec.ofNat 64 (9456+32*j)) ↦ₛ node d h (2*(a+j))) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ node d h (2*(a+j))) ∗ F)
    0x21bc68#64 target post yp yr ya yl y0 y1 y2 ?_)
  · frame_perm
  intro t tp tr ta ts ct _
  have rt := savedPlace y t a m j ry ts ct
  have chain : calleeSavedVRegs t = calleeSavedVRegs s := by
    rw [(KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2,cy,(KeepRegsV.of_calleeSaved (rs := []) (by simp) cw).2.2,cv,cu]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by rw [ts,ys,ws,vs,us]) rt chain)
  frame_perm

end Reduce

end Harness.Sha2.FBatch16
