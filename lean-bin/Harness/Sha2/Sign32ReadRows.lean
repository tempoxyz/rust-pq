import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32RowsLoop
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem initOutput (s : State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2233d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x2233f8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = ((s.sp + 616#64) + BitVec.ofNat 64 (64*0+22)) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (4288-64*0) →
      t.readReg64 (.gpr 25#5) = 0#64 →
      t.readReg64 (.gpr 26#5) = 1#64 → KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗
       ((s.sp + 4904#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4912#64) ↦₆₄ 1#64) ∗
       ((s.sp + 4920#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗
       memRegion (s.sp + 4904#64) 8 ∗
       memRegion (s.sp + 4912#64) 8 ∗
       memRegion (s.sp + 4920#64) 8 ∗ F) post := by
  have hcode := sign32_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4920 => ?_
  refine SepWP.exists_elim fun z4912 => ?_
  refine SepWP.exists_elim fun z4904 => ?_
  wp_sym_steps 8
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals try rfl
  all_goals try (simp [wp_norm];done)

  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem readRows (hmc : MemcpyOk) (s : State)
    (blocks : List (BitVec 8)) (hb : blocks.length = 4288) (off0 : Nat)
    (hf : off0+4*2144 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2233d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (gathered blocks 67).length off1 ptr1 → t.pc = 0x223458#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((gathered blocks 67).length) →
      t.readReg64 (.gpr 26#5) = ptr1 →
       KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (gathered blocks 67) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks 67).length)) ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4904#64) 8 ∗
       memRegion (s.sp + 4912#64) 8 ∗
       memRegion (s.sp + 4920#64) 8 ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 616#64) ↦ₛ blocks) ∗
       HeapAt off0 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (initOutput s
    (stackFrameAt s.sp 112 ∗
       ((s.sp + 616#64) ↦ₛ blocks) ∗
       HeapAt off0 ∗ F) target post hpc hrun hal ?_)
  · frame_perm
  intro u up ur ua us u19 u22 u25 u26 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (rowsLoop hmc blocks hb off0 hf 67 0 u 1#64 0 off0
    (((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗ F) target post rfl (by decide)
    (vmo_empty (s.sp + 4904#64) off0 (by omega)).1 up ur ua
    (by rw [us];exact u19) u22 u25 u26 ?_)
  · have em : gathered blocks 0 = [] := rfl
    rw [us,em,(vmo_empty (s.sp + 4904#64) off0 (by omega)).2]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,List.length_nil];show _ = _;frame_perm
  intro t cap1 ptr1 off1 hv tp tr ta ts tl tm kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 hv tp tr ta (ts.trans us) tl tm
     (ku.trans (KeepRegsV.mono (by decide) kt)))
  rw [us]

end Harness.Sha2.Sign32
