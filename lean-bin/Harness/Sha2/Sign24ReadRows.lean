import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24RowsLoop
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem initOutput (s : State) (tree : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c824#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21c848#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (64*0+22) →
      t.readReg64 (.gpr 22#5) = (s.sp + 688#64) →
      t.readReg64 (.gpr 28#5) = 0#64 →
      t.readReg64 (.gpr 20#5) = 1#64 →
      t.readReg64 (.gpr 21#5) = tree → KeepRegsV [23#5, 24#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦₆₄ tree) ∗
       ((s.sp + 4976#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4984#64) ↦₆₄ 1#64) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦₆₄ tree) ∗
       memRegion (s.sp + 4976#64) 8 ∗
       memRegion (s.sp + 4984#64) 8 ∗
       memRegion (s.sp + 4992#64) 8 ∗ F) post := by
  have hcode := sign24_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4992 => ?_
  refine SepWP.exists_elim fun z4984 => ?_
  refine SepWP.exists_elim fun z4976 => ?_
  wp_sym_steps 9
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals try rfl
  all_goals try (simp [wp_norm];done)

  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem readRows (hmc : MemcpyOk) (s : State) (tree : BitVec 64)
    (blocks : List (BitVec 8)) (hb : blocks.length = 3264) (off0 : Nat)
    (hf : off0+4*1224 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c824#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (gathered blocks 51).length off1 ptr1 → t.pc = 0x21c8a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((gathered blocks 51).length) →
      t.readReg64 (.gpr 20#5) = ptr1 →
      t.readReg64 (.gpr 21#5) = tree → KeepRegsV [23#5, 24#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 688#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4976#64) off0 cap1 ptr1 off1 (gathered blocks 51) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks 51).length)) ∗
       ((s.sp + 256#64) ↦₆₄ tree) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4976#64) 8 ∗
       memRegion (s.sp + 4984#64) 8 ∗
       memRegion (s.sp + 4992#64) 8 ∗
       ((s.sp + 256#64) ↦₆₄ tree) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 688#64) ↦ₛ blocks) ∗
       HeapAt off0 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (initOutput s tree
    (stackFrameAt s.sp 112 ∗
       ((s.sp + 688#64) ↦ₛ blocks) ∗
       HeapAt off0 ∗ F) target post hpc hrun hal ?_)
  · frame_perm
  intro u up ur ua us u19 u22 u28 u20 u21 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (rowsLoop hmc blocks hb off0 hf 51 0 u 1#64 0 off0
    (((s.sp + 256#64) ↦₆₄ tree) ∗ F) target post rfl (by decide)
    (vmo_empty (s.sp + 4976#64) off0 (by omega)).1 up ur ua
    u19 (by rw [us];exact u22) u28 u20 ?_)
  · have em : gathered blocks 0 = [] := rfl
    rw [us,em,(vmo_empty (s.sp + 4976#64) off0 (by omega)).2]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,List.length_nil];show _ = _;frame_perm
  intro t cap1 ptr1 off1 hv tp tr ta ts tl tm kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 hv tp tr ta (ts.trans us) tl tm
    ((kt.1 21#5 (by decide)).trans u21) (ku.trans (KeepRegsV.mono (by decide) kt)))
  rw [us]

end Harness.Sha2.Sign24
