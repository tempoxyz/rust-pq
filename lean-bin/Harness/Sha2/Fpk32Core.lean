import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Roll
import Harness.Sha2.Fpk32Feed
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

theorem scratch_zero (b : BitVec 64) (ws : List (BitVec 64)) (hw : ws.length = 16) :
    cells (b + 4528#64) 0 (arr ws 0) =
      ((b + 4528#64) ↦ₛ enc64 ws) ∗ ((b + 4656#64) ↦ₛ List.replicate 512 0#8) := by
  show cells (b + 4528#64) 0 ((ws ++ List.replicate 64 0#64).map some) = _
  rw [cells_enc64, enc64_append, enc64_replicate_zero, pointsToBytes_append, enc64_length, hw]
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]

theorem scratch_done (b : BitVec 64) (ws : List (BitVec 64)) :
    cells (b + 4528#64) 0 (arr ws 64) = ((b + 4528#64) ↦ₛ enc64 (W ws 64)) := by
  show cells (b + 4528#64) 0 ((W ws 64 ++ List.replicate 0 0#64).map some) = _
  rw [List.replicate_zero, List.append_nil, cells_enc64]
  simp only [Nat.mul_zero, BitVec.add_zero]

set_option maxHeartbeats 28000000 in
theorem compress (s : State) (d : Args) (hmc : MemcpyOk) (out : BitVec 64) (i : Nat) (blk : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225470#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = 0#64) (r : Work s out)
    (next : ∀ t : State, t.pc = 0x225584#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Finish t d i out → RoundState t (rounds (Spec.SHA512.schedule blk) (iv d) 80) →
      t.readReg64 (.gpr 13#5) = (rounds (Spec.SHA512.schedule blk) (iv d) 80).2.1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       ((s.sp + 4528#64) ↦ₛ enc64 (Spec.SHA512.blockWords blk)) ∗
       ((s.sp + 4656#64) ↦ₛ List.replicate 512 0#8) ∗ F) post := by
  let wl := Spec.SHA512.schedule blk
  have hw : wl.length = 80 := by
    change (W (Spec.SHA512.blockWords blk) 64).length = 80
    rw [W_length,blockWords_length]
  have hw' : (enc64 wl).length = 640 := by rw [enc64_length,hw]
  refine C512.pre_eq ?_ (scheduleLoop (s.sp + 4528#64) (Spec.SHA512.blockWords blk) (blockWords_length blk) 64 0 s
    (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       F)
    target post rfl (by decide) hpc hrun hal r.2.2.1 x8 ?_)
  · rw [scratch_zero _ _ (blockWords_length blk)];frame_perm
  intro u up ur ua us cu
  have ru : Work u out := by
    obtain ⟨x20, x22, x26, x29⟩ := r
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(cu.1 20#5 (by decide))];exact x20
    · rw [(cu.1 22#5 (by decide)),us];exact x22
    · rw [(cu.1 26#5 (by decide)),us];exact x26
    · rw [cu.2.1];exact x29
  refine C512.pre_eq ?_ (cpSchedule u hmc out wl hw (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       F)
    target post up ur ua ru ?_)
  · rw [us,scratch_done]
    rw [← show wl = W (Spec.SHA512.blockWords blk) 64 from rfl]; frame_perm
  intro v vp vr va vs rv cv
  refine C512.pre_eq ?_ (roll v d out i wl hw (((s.sp + 4528#64) ↦ₛ enc64 wl) ∗
       F)
    target post vp vr va rv ?_)
  · rw [vs,us]; frame_perm
  intro t tp tr ta ts ft rt tb ct
  rw [vs,us] at ts ⊢
  dsimp only [wl] at rt tb
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ft rt tb (ct.trans (cv.trans cu.2.2)))
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 3888#64)) hw') ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 4528#64)) hw') ?_
  exact Entails.of_eq (by frame_perm)

set_option maxHeartbeats 16000000 in
theorem runBlock (s : State) (d : Args) (hmc : MemcpyOk) (out : BitVec 64) (i : Nat) (blk : List (BitVec 8)) (j ti : Nat)
    (g : Good d 32) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225470#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = 0#64) (r : Work s out)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x2256c0#64 else 0x22510c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Rise t d (i+1) j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦ₛ truncH (Spec.SHA512.compress (seedSt512 d.pk) blk)) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 240#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 240#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       ((s.sp + 4528#64) ↦ₛ enc64 (Spec.SHA512.blockWords blk)) ∗
       ((s.sp + 4656#64) ↦ₛ List.replicate 512 0#8) ∗ F) post := by
  refine C512.pre_eq ?_ (compress s d hmc out i blk (memRegion out 32 ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 240#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       F)
      target post hpc hrun hal x8 r ?_)
  · frame_perm
  intro u up ur ua us fu ru hb cu
  refine C512.pre_eq ?_ (feedBack u d out i j ti _ g hi
    (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       F) target post up ur ua fu ru hb ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us,feed_eq]
  try frame_perm

end Harness.Sha2.Fpk32
