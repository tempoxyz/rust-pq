import Harness.Sha2.Thash16Code
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Kg16Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Thash16Calls
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Sha2.Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 7000000 in
theorem hash (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (out seed mp : BitVec 64) (st : List (BitVec 32)) (data : List (BitVec 8)) (len off : Nat)
    (hst : st.length = 8) (hlen : data.length = 22+len)
    (hf : off+2048 ≤ 0x1000000) (hd : data.length < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a12c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (x20 : s.readReg64 (.gpr 20#5) = seed)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x23 : s.readReg64 (.gpr 23#5) = mp)
    (x24 : s.readReg64 (.gpr 24#5) = 22#64)
    (next : ∀ t : State, t.pc = 0x21a158#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegs [27#5,28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (22+len)) ∗
       (mp ↦ₛ data) ∗
       ((seed + 64#64) ↦ₛ enc32 st) ∗
       KTab ∗
       (out ↦ₛ (SF256.sha256From st 64 data).take 16) ∗
       memRegion (s.sp + 32#64) 32 ∗
       stackFrameAt s.sp 720 ∗
       SF256.HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 22#64) ∗
       (mp ↦ₛ data) ∗
       ((seed + 64#64) ↦ₛ enc32 st) ∗
       KTab ∗
       memRegion out 16 ∗
       memRegion (s.sp + 32#64) 32 ∗
       stackFrameAt s.sp 720 ∗
       HeapAt off ∗ F) post := by
  have hl : (SF256.sha256From st 64 data).length = 32 := by
    simp only [SF256.sha256From,digest_length,SF256.foldB_length _ _ hst]
  have hn : ((SF256.sha256From st 64 data).take 16).length = 16 := by rw [List.length_take,hl];rfl
  refine toSha s seed mp len _ target post hpc hrun hal x20 x21 x23 x24 ?_
  intro a ap ar aa as' al a0 a1 a2 a3 a4 ka
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.call256 (Buf.from256 hms hmc) a (s.sp + 32#64) (seed + 64#64)
    st 64 mp data off hst (by omega) hf (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (22+len)) ∗ memRegion out 16 ∗ F)
    0x21a148#64 target post ap ar aa al a0 a1 a2 a3 (by rwa [hlen]) ?_)
  · rw [as'];frame_perm
  intro b bp br ba bs cb
  have bs0 := bs.trans as'
  have kb := ka.trans (KeepRegs.of_calleeSaved (by decide) cb)
  refine toResult b out _ target post bp br ba ((kb.1 19#5 (by decide)).trans x19) ?_
  intro c cp cr ca cs cl c0 c1 c2 kc
  rw [Mgf.split_take (s.sp + 32#64) (SF256.sha256From st 64 data) 16 (by omega)]
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy hmc c out (s.sp + 32#64) ((SF256.sha256From st 64 data).take 16) (by omega)
    ((((s.sp + 32#64) + 16#64) ↦ₛ (SF256.sha256From st 64 data).drop 16) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (22+len)) ∗
       (mp ↦ₛ data) ∗
       ((seed + 64#64) ↦ₛ enc32 st) ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       SF256.HeapPost off ∗
       F)
    0x21a158#64 target post cp cr ca cl c0 (by rwa [bs0] at c1) (by rwa [hn]) ?_)
  · rw [as',hn]; frame_perm
  intro d dp dr da ds cd _
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left (Q := ((out ↦ₛ (SF256.sha256From st 64 data).take 16) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (22+len)) ∗
       (mp ↦ₛ data) ∗
       ((seed + 64#64) ↦ₛ enc32 st) ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       SF256.HeapPost off ∗
       F))
    (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 32#64)) hl)) ?_)
  · rw [Mgf.split_take (s.sp + 32#64) (SF256.sha256From st 64 data) 16 (by omega)]
    frame_perm
  refine Harness.Sha2.Sched.pre_eq ?_ (next d dp dr da (ds.trans (cs.trans bs0))
    (((KeepRegs.mono (rs' := [27#5, 28#5]) (by decide) kb).trans kc).trans (KeepRegs.of_calleeSaved (by decide) cd)))
  · frame_perm

end Harness.Sha2.Thash16
