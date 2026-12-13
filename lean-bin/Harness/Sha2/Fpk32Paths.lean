import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Ascend
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
theorem paths (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224e8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x224e90#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 48#64) 200 ∗
       memRegion (s.sp + 3888#64) 1280 ∗
       row s.sp d d.a 0 d.k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       memRegion (s.sp + 3888#64) 1280 ∗
       row s.sp d 0 0 d.k ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 64#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 216#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 240#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 244#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3888#64)) (N := 1280) (n := 640) (k := 640)
      (b' := (s.sp + 4528#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine C512.pre_eq ?_ (ascend s d hms hmc g
    (memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 244#64) 4 ∗
       F) target post hpc hrun hal x25 x28 ?_)
  · frame_perm
  intro t tp tr ta ts t28 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t28 ct)
  rw [memRegion_split' (b := (s.sp + 48#64)) (N := 200) (n := 8) (k := 192)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 192) (n := 8) (k := 184)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 184) (n := 8) (k := 176)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 176) (n := 8) (k := 168)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 168) (n := 8) (k := 160)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 160) (n := 8) (k := 152)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 152) (n := 8) (k := 144)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 144) (n := 8) (k := 136)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 136) (n := 8) (k := 128)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 120) (n := 8) (k := 112)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 112) (n := 8) (k := 104)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 216#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 240#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 244#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3888#64)) (N := 1280) (n := 640) (k := 640)
      (b' := (s.sp + 4528#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 56#64) (BitVec.ofNat 64 d.a)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 152#64) (BitVec.ofNat 64 d.k)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 160#64) (BitVec.ofNat 64 (d.a+1))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 192#64) (d.sigp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 200#64) (BitVec.ofNat 64 d.sig.length)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk32
