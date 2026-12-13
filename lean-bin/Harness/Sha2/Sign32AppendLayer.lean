import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32LayerSpace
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
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem layerRoom (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (cap off g : Nat) (data : List (BitVec 8)) (msg root : List (BitVec 8)) (hmsg : msg.length = 32) (hroot : root.length = 32)
    (hv : VJg g cap (data.length)) (hg : 8 < g) (hf : off+2*(data.length+g) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x22364c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 g)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 data.length)
    (x28 : s.readReg64 (.gpr 28#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      VJg g cap1 (data.length+g) → data.length+g ≤ cap1 → off ≤ off1 → off1 ≤ off+2*(data.length+g) →
      t.pc = 0x22367c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 28#5) = ptr1 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VJ (s.sp + 504#64) cap1 ptr1 data ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off1 ∗
       ((s.sp + 528#64) ↦ₛ root) ∗
       ((s.sp + 616#64) ↦ₛ root) ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VJ (s.sp + 504#64) cap ptr data ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       ((s.sp + 616#64) ↦ₛ root) ∗ F) post := by
  have h1 := hv.1
  have h4 := hv.2.2.2
  refine Harness.Sha2.Sched.pre_eq ?_ (advanceMessage s msg root hmsg hroot cap data.length g h1
    (by omega) (by omega) (((s.sp + 512#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) (cap-data.length) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗ F) target post hpc hrun hal x25 x24 ?_)
  · rw [VJ];simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro u up ur ua us ul ku
  by_cases ok : data.length+g ≤ cap
  · rw [ite_eq_left ok] at up
    refine Harness.Sha2.Sched.pre_eq ?_ (next u cap ptr off emp (vjg_put g cap data.length hv ok)
      ok (by omega) (by omega) up ur ua us ul ((ku.1 28#5 (by decide)).trans x28) (KeepRegsV.mono (by decide) ku))
    rw [emp_sepConj,VJ];simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  · rw [ite_eq_right ok] at up
    have full := vjg_full g cap data.length hv (by omega)
    rw [full] at ul
    refine Harness.Sha2.Sched.pre_eq ?_ (growLayers hmc u ptr cap off g data full (full ▸ hv)
      hg (by omega) (((s.sp + 528#64) ↦ₛ root) ∗
       ((s.sp + 616#64) ↦ₛ root) ∗ F) target post up ur ua ul ((ku.1 25#5 (by decide)).trans x25) ?_)
    · rw [us,VJ,full];simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
    intro t cap1 ptr1 off1 J hv1 room lo hi tp tr ta ts tl tm kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 J (by rw [full];exact hv1)
      (by omega) lo (by omega) tp tr ta (ts.trans us) (by rw [full];exact tl) tm
      ((KeepRegsV.mono (by decide) ku).trans kt))
    rw [us,full];frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem copyLayer (hmc : MemcpyOk) (s : State)
    (ptr src : BitVec 64) (cap g : Nat) (data sig : List (BitVec 8))
    (hsig : sig.length = g) (room : data.length + g ≤ cap) (hcap : cap < 2^28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x22367c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 data.length)
    (x28 : s.readReg64 (.gpr 28#5) = ptr)
    (x26 : s.readReg64 (.gpr 26#5) = src)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 g)
    (next : ∀ t : State, t.pc = 0x22368c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 g →
      t.readReg64 (.gpr 28#5) = ptr →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VJ (s.sp + 504#64) cap ptr (data ++ sig) ∗
       (src ↦ₛ sig) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VJ (s.sp + 504#64) cap ptr data ∗
       (src ↦ₛ sig) ∗ F) post := by
  have hcode := sign32_hasCode
  rw [vj_room _ _ _ _ _ room (by omega)]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_memcpy_n hmc _ (ptr + BitVec.ofNat 64 data.length) src sig g hsig (by omega)
    (((s.sp + 504#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 512#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length+g)) (cap-(data.length+g)) ∗ F) 0x22368c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    (by simpa only [wp_norm,x24] using ct.2.2.2.2.2.1) (by simpa only [wp_norm,x25] using ct.2.2.2.2.2.2.1) (by simpa only [wp_norm,x28] using ct.2.2.2.2.2.2.2.2.2.1) ?_)
  · rw [← vj_put _ _ _ _ _ _ hsig];simp only [BitVec.add_assoc,BitVec.reduceAdd];try frame_perm
  · refine ⟨fun r hr => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [wp_norm] using ct.1
      · simpa only [wp_norm] using ct.2.1
      · simpa only [wp_norm] using ct.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.1
    · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.2

end Harness.Sha2.Sign32
