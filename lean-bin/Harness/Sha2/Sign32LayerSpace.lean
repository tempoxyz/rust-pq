import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Layer
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy32LayerTail
import Harness.Sha2.Vfy32LayerCall
import Harness.Shake.Sign16Layer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 32000000 in
theorem advanceMessage (s : State) (msg root : List (BitVec 8))
    (hmsg : msg.length = 32) (hroot : root.length = 32) (cap len g : Nat) (h1 : len ≤ cap)
    (h2 : cap < 2^28) (h3 : g < 2^28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x22364c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 g)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = (if len+g ≤ cap then 0x22367c#64 else 0x2236bc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 len → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 504#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 528#64) ↦ₛ root) ∗
       ((s.sp + 616#64) ↦ₛ root) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 504#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       ((s.sp + 616#64) ↦ₛ root) ∗ F) post := by
  have hcode := sign32_hasCode
  have sub := sub_ofNat' cap len h1 (by omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := Shake.Climb32.len32 msg hmsg
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, rfl⟩ := Shake.Climb32.len32 root hroot
  rw [Shake.Climb32.split32 (s.sp + 528#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    Shake.Climb32.split32 (s.sp + 616#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Shake.Climb32.split32 (s.sp + 528#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      Shake.Climb32.split32 (s.sp + 616#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
    simp only [BitVec.add_assoc,BitVec.reduceAdd];try frame_perm
  · simp only [wp_norm,ult_nat (cap-len) g (by omega) (by omega),decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 26000000 in
theorem growLayers (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (cap off g : Nat) (data : List (BitVec 8))
    (full : data.length = cap) (hv : VJg g cap cap) (hg : 8 < g) (hf : off+2*(cap+g) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2236bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 cap)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 g)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      VJg g cap1 (cap+g) → cap+g ≤ cap1 → off ≤ off1 → off1 ≤ off+2*(cap+g) →
      t.pc = 0x22367c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 cap →
      t.readReg64 (.gpr 28#5) = ptr1 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VJ (s.sp + 504#64) cap1 ptr1 data ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off1 ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VJ (s.sp + 504#64) cap ptr data ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗ F) post := by
  have hcode := sign32_hasCode
  obtain ⟨vh,room,bd⟩ := vjg_grow g cap hg hv
  unfold VJ
  rw [full,Nat.sub_self,memRegion_zero,sepConj_emp]
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) _ (s.sp + 504#64) ptr cap cap g off data full
    (by omega) (by omega) (by omega) (by omega) (((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ F) 0x2236d4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,HeapAt];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu
  have cs : CalleeSavedPreserved s u := by simpa only [CalleeSavedPreserved,wp_norm] using cu
  have ss : u.sp = s.sp := by simpa only [wp_norm] using us
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  rw [← ss]
  wp_sym_steps 3
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ _ (newPtr1 off) (off+rnc1 cap g cap)
    ((ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off-off))
    vh room (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [ss,VJ,full];simp only [wp_norm,HeapAt,newPtr1,BitVec.add_assoc];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm,ss]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine (KeepRegsV.mono (by decide : ∀ r ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 29#5], r ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]) (Signing.saved cs)).trans ?_
    refine ⟨fun r hr => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign32
