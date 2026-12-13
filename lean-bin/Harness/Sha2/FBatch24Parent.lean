import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Wrap
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16 Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
theorem ascend (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7)
    (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222970#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = 3#64)
    (x24 : s.readReg64 (.gpr 24#5) = d.seed)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2^z))
    (next : ∀ t : State, t.pc = 0x222ee8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9424 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 40 ∗
       ((s.sp + 80#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 88#64) 40 ∗
       ((s.sp + 128#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 132#64) 4 ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (gate s d z hz
    (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       memRegion (s.sp + 40#64) 40 ∗
       ((s.sp + 80#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 88#64) 40 ∗
       ((s.sp + 128#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 132#64) 4 ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 ∗ F) target post hpc hrun hal x19 x24 x28 ?_)
  · frame_perm
  intro v vp vr va vs v19 v24 v28 cv
  by_cases e : z = 0
  · subst z
    rw [ite_eq_left rfl] at vp
    refine SepWP.weaken_pre ?_ (next v vp vr va vs cv)
    exact Mgf.ent1 (F := F) (by frame_perm) (leafOnly s d out i) (by exact Entails.of_eq (by simp only [sepConj_assoc]))
  rw [ite_eq_right e] at vp
  refine Harness.Sha2.Sched.pre_eq ?_ (spill v d z
    (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 104#64) 16 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 12512#64) 1280 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ F) target post vp vr va v19 v24 v28 ?_)
  · rw [vs,memRegion_split' (b := (s.sp + 40#64)) (N := 40) (n := 4) (k := 36)
      (b' := (s.sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 44#64)) (N := 36) (n := 4) (k := 32)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 24) (n := 16) (k := 8)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro u up ur ua us ru cu
  refine SepWP.weaken_pre ?_ (levels d i z f hz hms hmc z 0 u
    (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 104#64) 16 ∗
       memRegion (s.sp + 156#64) 4 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗ F) target post (Nat.zero_add _) (by rw [ite_eq_right (by omega : 0 ≠ z)]; exact up) ur ua ru ?_)
  · rw [us,vs]
    refine Mgf.ent1 (F := F) (by simp only [sepConj_assoc]) (ready s d out i z) ?_
    exact Entails.of_eq (by simp only [sepConj_assoc])
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans (us.trans vs)) (ct.trans (cu.trans cv)))
  rw [us,vs]
  refine Mgf.ent1 (F := F) (by simp only [sepConj_assoc]) (closeLevel s d out i z) ?_
  exact Entails.of_eq (by simp only [sepConj_assoc])

end Reduce

theorem drive (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 24) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221d50#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x222ee8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9424 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9440 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 9440#64) 3072 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 ∗ F) post := by
  refine beginTree s d out i z f hz g hms hmc F target post hpc hrun hal r ?_
  intro u up ur ua us u19 u24 u28 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (Reduce.ascend u d out i z f hz hms hmc F target post up ur ua u19 u24 u28 ?_)
  · rw [us]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ct.trans cu))
  rw [us]

end Harness.Sha2.FBatch24
