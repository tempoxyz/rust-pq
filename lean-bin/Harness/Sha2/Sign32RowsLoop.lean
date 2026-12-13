import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Gather
import Harness.Sha2.Sign32Copy
import Harness.Sha2.Sign32Increase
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
set_option maxHeartbeats 22000000 in
theorem emitRow (hmc : MemcpyOk) (s : State) (blocks : List (BitVec 8))
    (hb : blocks.length = 4288) (i : Nat) (hi : i < 67) (ptr : BitVec 64) (off0 cap off : Nat)
    (hv : VIo off0 cap (gathered blocks i).length off ptr) (hf : off0+4*2144 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2233f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = ((s.sp + 616#64) + BitVec.ofNat 64 (64*i+22)))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (4288-64*i))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((gathered blocks i).length))
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (gathered blocks (i+1)).length off1 ptr1 → t.pc = (if i+1=67 then 0x223458#64 else 0x2233f8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = ((s.sp + 616#64) + BitVec.ofNat 64 (64*(i+1)+22)) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (4288-64*(i+1)) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((gathered blocks (i+1)).length) →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (gathered blocks (i+1)) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks (i+1)).length)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 616#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4904#64) off0 cap ptr off (gathered blocks i) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks i).length)) ∗ F) post := by
  have room : off0+4*((gathered blocks i).length+32) ≤ 0x1000000 := by
    rw [gathered_len _ hb i (by omega)];omega
  refine Harness.Sha2.Sched.pre_eq ?_ (pushWots hmc s ptr off0 cap off (gathered blocks i) hv room (takeRow blocks i)
    (rowLength _ hb _ hi) ((s.sp + 616#64) + BitVec.ofNat 64 (64*i+22)) (by rw [x19])
    (((s.sp + 616#64) ↦ₛ blocks.take (64*i+22)) ∗
       ((((s.sp + 616#64) + BitVec.ofNat 64 (64*i+22)) + 32#64) ↦ₛ (blocks.drop (64*i+22)).drop 32) ∗ F) target post hpc hrun hal x25 x26 ?_)
  · rw [selectRow _ _ hb i hi];frame_perm
  intro u cap1 ptr1 off1 hv1 up ur ua us ul um ku
  have inc : (gathered blocks (i+1)).length = (gathered blocks i).length+32 := by
    rw [gathered_succ,List.length_append,rowLength _ hb _ hi]
  refine Harness.Sha2.Sched.pre_eq ?_ (advanceRow u i (gathered blocks i).length hi
    (((s.sp + 616#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (gathered blocks (i+1)) ∗
       stackFrameAt s.sp 112 ∗ F) target post up ur ua (by rw [us];exact ((ku.1 19#5 (by decide)).trans x19)) ((ku.1 22#5 (by decide)).trans x22) ul ?_)
  · rw [us,gathered_succ,selectRow _ _ hb i hi];frame_perm
  intro t tp tr ta ts t19 t22 tl kt
  rw [us] at t19 ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 (by rw [inc];exact hv1) tp tr ta (ts.trans us)
    t19 t22 (by rw [inc];exact tl) ((kt.1 26#5 (by decide)).trans um)
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [inc];frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem rowsLoop (hmc : MemcpyOk) (blocks : List (BitVec 8)) (hb : blocks.length = 4288)
    (off0 : Nat) (hf : off0+4*2144 ≤ 0x1000000) (r : Nat) :
    ∀ (i : Nat) (s : State) (ptr : BitVec 64) (cap off : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i+r=67 → i<67 → VIo off0 cap (gathered blocks i).length off ptr →
    s.pc = 0x2233f8#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = ((s.sp + 616#64) + BitVec.ofNat 64 (64*i+22)) →
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (4288-64*i) →
      s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((gathered blocks i).length) →
      s.readReg64 (.gpr 26#5) = ptr →
    (∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (gathered blocks 67).length off1 ptr1 → t.pc = 0x223458#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((gathered blocks 67).length) →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (gathered blocks 67) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks 67).length)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 616#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4904#64) off0 cap ptr off (gathered blocks i) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks i).length)) ∗ F) post := by
  induction r with
  | zero => intro i s ptr cap off F target post c hi;omega
  | succ r ih =>
    intro i s ptr cap off F target post c hi hv hp hr ha x19 x22 x25 x26 next
    refine emitRow hmc s blocks hb i hi ptr off0 cap off hv hf F target post hp hr ha x19 x22 x25 x26 ?_
    intro u cu p ou vi up ur ua us u19 u22 ul um ku
    by_cases done : i+1=67
    · rw [ite_eq_left done] at up
      rw [done] at vi ul ⊢
      exact next u cu p ou vi up ur ua us ul um ku
    · rw [ite_eq_right done] at up
      refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u p cu ou F target post (by omega) (by omega)
        vi up ur ua (by rw [us];exact u19) u22 ul um ?_)
      · rw [us]
      intro t cap1 ptr1 off1 v tp tr ta ts tl tm kt
      refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 v tp tr ta (ts.trans us) tl tm (ku.trans kt))
      rw [us]

end Harness.Sha2.Sign32
