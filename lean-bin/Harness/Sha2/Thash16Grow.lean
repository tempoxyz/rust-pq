import Harness.Sha2.Thash16Code
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Kg16Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Thash16Calls
import Harness.Sha2.Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

/- Grow the serialized address and append all input bytes. -/
set_option maxHeartbeats 6400000 in
theorem append (hmc : MemcpyOk) (s : State) (mp : BitVec 64)
    (ad msg : List (BitVec 8)) (off : Nat) (ha : ad.length = 22)
    (hl : 22 < msg.length) (hf : off+44+msg.length ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a174#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 msg.length)
    (x22 : s.readReg64 (.gpr 22#5) = mp)
    (x24 : s.readReg64 (.gpr 24#5) = 22#64)
    (next : ∀ t : State, t.pc = 0x21a12c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = (newPtr1 (off+22)) →
      t.readReg64 (.gpr 24#5) = 22#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       ((s.sp + 16#64) ↦₆₄ (newPtr1 (off+22))) ∗
       ((s.sp + 24#64) ↦₆₄ 22#64) ∗
       ((newPtr1 (off+22)) ↦ₛ (ad ++ msg)) ∗
       ((newPtr1 off) ↦ₛ ad) ∗
       (mp ↦ₛ msg) ∗
       HeapAt (off+22+(22+msg.length)) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 8#64) ↦₆₄ 22#64) ∗
       ((s.sp + 16#64) ↦₆₄ (newPtr1 off)) ∗
       ((s.sp + 24#64) ↦₆₄ 22#64) ∗
       ((newPtr1 off) ↦ₛ ad) ∗
       (mp ↦ₛ msg) ∗
       HeapAt (off+22) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  refine toReserve s msg.length _ target post hpc hrun hal x21 x24 ?_
  intro a ap ar aa as' al a0 a1 a2 a3 a4 ka
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.extend hmc a (s.sp+8#64) (newPtr1 off) ad 22
    msg.length (off+22) ha (by decide) (by omega) (by omega)
    (((s.sp + 24#64) ↦₆₄ 22#64) ∗ (mp ↦ₛ msg) ∗ F) 0x21a18c#64 target post
    ap ar aa al a0 a1 a2 a3 a4 ?_)
  · rw [as']
    simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro b bp br ba bs cb
  have bs0 := bs.trans as'
  have kb := ka.trans (KeepRegs.of_calleeSaved (by decide) cb)
  refine Harness.Sha2.Sched.pre_eq ?_ (toCopy b mp (newPtr1 (off+22)) msg.length
    (((s.sp + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
     ((newPtr1 (off+22)) ↦ₛ ad) ∗
     memRegion ((newPtr1 (off+22)) + 22#64) msg.length ∗
     ((newPtr1 off) ↦ₛ ad) ∗
       (mp ↦ₛ msg) ∗
     HeapAt (off+22+(22+msg.length)) ∗
     stackFrameAt s.sp 112 ∗
     F)
    target post bp br ba ((kb.1 21#5 (by decide)).trans x21) ((kb.1 22#5 (by decide)).trans x22) ?_)
  · rw [as',bs0]
    simp only [BitVec.add_assoc,BitVec.reduceAdd]; frame_perm
  intro c cp cr ca cs cl c0 c1 c2 c23 c24 kc
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy hmc c ((newPtr1 (off+22)) + 22#64) mp msg (by omega)
    (((s.sp + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       ((s.sp + 16#64) ↦₆₄ (newPtr1 (off+22))) ∗
       ((s.sp + 24#64) ↦₆₄ 22#64) ∗
     ((newPtr1 (off+22)) ↦ₛ ad) ∗
     ((newPtr1 off) ↦ₛ ad) ∗
     HeapAt (off+22+(22+msg.length)) ∗
     stackFrameAt s.sp 112 ∗
     F)
    0x21a12c#64 target post cp cr ca cl c0 c1 c2 ?_)
  · rw [bs0];frame_perm
  intro d dp dr da ds cd _
  refine Harness.Sha2.Sched.pre_eq ?_ (next d dp dr da (ds.trans (cs.trans bs0)) (cd.2.2.2.2.1.trans c23)
    (cd.2.2.2.2.2.1.trans c24) ((kb.trans kc).trans (KeepRegs.of_calleeSaved (by decide) cd)))
  rw [pointsToBytes_append,ha]; frame_perm

end Harness.Sha2.Thash16
