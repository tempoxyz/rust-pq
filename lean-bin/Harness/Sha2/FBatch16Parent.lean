import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentClose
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem ascend (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21baf4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (next : ∀ t : State, t.pc = 0x21bd28#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9440 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 12 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗
       memRegion (s.sp + 64#64) 72 ∗
       ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 240#64) 8192 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post := by
  rcases Nat.eq_zero_or_pos z with rfl | pos
  · refine Mgf.pf (by sep_focus) (zeroHeight s _ target post hpc hrun hal x23 ?_)
    intro t tp tr ta ts ct
    refine SepWP.weaken_pre ?_ (next t tp tr ta ts ct)
    refine Mgf.ent1 (F := F) (by frame_perm) (leafOnly s d out i) ?_
    exact Entails.of_eq (by frame_perm)
  refine Harness.Sha2.Sched.pre_eq ?_ (prime s z pos hz (((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 52#64) 4 ∗
       memRegion (s.sp + 64#64) 64 ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 240#64) 8192 ∗
       memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 48#64) 4 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       (d.skp ↦ₛ d.sk) ∗
       Tables ∗
       d.A ∗ F)
    target post hpc hrun hal x22 x23 ?_)
  · rw [memRegion_split' (b := (s.sp + 16#64)) (N := 12) (n := 8) (k := 4)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 48#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 52#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 64#64)) (N := 72) (n := 64) (k := 8)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro u up ur ua us u19 u21 u22 u23 u26 u27 u29 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (levels d i z f hz hms hmc z 0 u
    (lanes (i*2^z) 0 (2^z)) (lanes (i*2^z) 1 (2^z)) (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 48#64) 4 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 192#64) 4 ∗
       (d.skp ↦ₛ d.sk) ∗
       Tables ∗
       d.A ∗ F) target post (Nat.zero_add _)
    (lenL _ _ _ (wide hz)) (lenL _ _ _ (wide hz))
    (by rw [ite_eq_right (by omega : 0 ≠ z)];exact up) ur ua
    (by rw [us];exact u19) u21 u22 u23 (by rw [us];exact u26) u27 u29 ?_)
  · rw [us,Steady,Nat.sub_zero];frame_perm
  intro t xs ys tp tr ta ts ct hx hy
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) (ct.trans cu))
  rw [us]
  refine Mgf.ent1 (F := (Tier s.sp d z i 1 ∗ (d.skp ↦ₛ d.sk) ∗ d.A ∗ Tables ∗ F))
    (by frame_perm) (closeStack s d out i z xs ys hx hy) ?_
  exact Entails.of_eq (by frame_perm)

end Reduce

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem drive (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 16) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a71c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x21bd28#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9440 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9456 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 9456#64) 2048 ∗ F) post := by
  refine beginTree s d out i z f hz g hms hmc F target post hpc hrun hal r ?_
  intro u up ur ua us u22 u23 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (Reduce.ascend u d out i z f hz hms hmc F target post up ur ua u22 u23 ?_)
  · rw [us]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ct.trans cu))
  rw [us]

end Harness.Sha2.FBatch16
