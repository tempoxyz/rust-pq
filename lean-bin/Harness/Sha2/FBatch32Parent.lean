import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Wrap
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16 Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
theorem ascend (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7)
    (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2297bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z))
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x229e18#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 9448 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 64 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 120#64) 40 ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (gate s d z hz
    (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       memRegion (s.sp + 48#64) 64 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 120#64) 40 ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ∗ F) target post hpc hrun hal x21 x22 x25 ?_)
  · frame_perm
  intro v vp vr va vs v21 v22 v25 cv
  by_cases e : z = 0
  · subst z
    rw [ite_eq_left rfl] at vp
    refine SepWP.weaken_pre ?_ (next v vp vr va vs cv)
    exact Mgf.ent1 (F := F) (by frame_perm) (leafOnly s d out i) (by exact Entails.of_eq (by simp only [sepConj_assoc]))
  rw [ite_eq_right e] at vp
  refine Harness.Sha2.Sched.pre_eq ?_ (spill v d z
    (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 4 ∗
       memRegion (s.sp + 128#64) 32 ∗
       memRegion (s.sp + 164#64) 4 ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 13568#64) 1280 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ F) target post vp vr va v21 v22 v25 ?_)
  · rw [vs,memRegion_split' (b := (s.sp + 48#64)) (N := 64) (n := 4) (k := 60)
      (b' := (s.sp + 52#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 52#64)) (N := 60) (n := 4) (k := 56)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro u up ur ua us ru cu
  refine SepWP.weaken_pre ?_ (levels d i z f hz hms hmc z 0 u
    (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 48#64) 4 ∗
       memRegion (s.sp + 136#64) 16 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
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

theorem drive (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 32) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2283c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x229e18#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 9448 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9472 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 9472#64) 4096 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ∗ F) post := by
  refine beginTree s d out i z f hz g hms hmc F target post hpc hrun hal r ?_
  intro u up ur ua us u21 u22 u25 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (Reduce.ascend u d out i z f hz hms hmc F target post up ur ua u21 u22 u25 ?_)
  · rw [us]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ct.trans cu))
  rw [us]

end Harness.Sha2.FBatch32
