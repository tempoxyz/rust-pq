import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Leaves
import Harness.Sha2.FBatch32Tier
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem retireSlots (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    (s.sp ↦₆₄ 0#64) ∗
       memRegion (s.sp + 8#64) 8 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 16 ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 72#64) 40 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 128#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 144#64) 8 ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ⊢
    memRegion s.sp 16 ∗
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
       memRegion (s.sp + 192#64) 64 := by
  rw [memRegion_split' (b := s.sp) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 64) (n := 16) (k := 48)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion s.sp (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 64#64) (d.seed)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 120#64) (d.ap)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 128#64) (0xfffffff800000000#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 136#64) (0xffffffe8fffffff0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 152#64) (d.skp)) ?_
  exact Entails.of_eq (by frame_perm)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem recycle (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (hz : z ≤ 7) :
    (s.sp ↦₆₄ 0#64) ∗
       memRegion (s.sp + 8#64) 8 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 16 ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 72#64) 40 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 128#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 144#64) 8 ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       ((s.sp + 256#64) ↦ₛ rows (hashed d) (i*2^z) (2^z)) ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 9472#64) ↦ₛ rows (leaf d) (i*2^z) (2^z)) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*(2^z))) (32*(128-(2^z))) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ⊢
    memRegion s.sp 16 ∗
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
       memRegion (s.sp + 13568#64) 1280 := by
  have h := wide hz
  rw [levelZero]
  refine Mgf.ent1 (by sep_focus) (retireSlots s d out i z) ?_
  rw [memRegion_split' (b := (s.sp + 256#64)) (N := 9216) (n := 8192) (k := 1024)
      (b' := (s.sp + 8448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 8448#64)) (N := 1024) (n := 512) (k := 512)
      (b' := (s.sp + 8960#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 8448#64)) (by rw [enc32_length,lenL _ _ _ h] : (enc32 (lanes (i*2^z) 0 (2^z))).length = 512)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 8960#64)) (by rw [enc32_length,lenL _ _ _ h] : (enc32 (lanes (i*2^z) 1 (2^z))).length = 512)) ?_
  refine Mgf.ent1 (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 256#64))
      (lengthRows (hashed d) _ (hash_len d) (i*2^z) (2^z))) ?_
  refine Mgf.ent1 (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z))))
      (List.length_replicate (a := 0#8) (n := 64*(128-2^z)))) ?_
  rw [memRegion_split' (b := (s.sp + 256#64)) (N := 8192) (n := 64*(2^z)) (k := 64*(128-2^z))
    (b' := (s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z)))) (by omega) rfl (by decide)]
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem beginTree (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 32) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2283c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x2297bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z) →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 25#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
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
  refine Harness.Sha2.Sched.pre_eq ?_ (treeLeaves s d out i z f hz g hms hmc
    ((0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ∗ F) target post hpc hrun hal r ?_)
  · try frame_perm
  intro t tp tr ta ts t21 t22 t25 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t21 t22 t25 ct)
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans (sepConj_mono_left (Q := F) (recycle s d out i z hz)) (Entails.of_eq ?_))
  all_goals simp only [sepConj_assoc]

end Harness.Sha2.FBatch32
