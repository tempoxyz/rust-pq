import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Gather
import Harness.Sha2.Sign24Copy
import Harness.Sha2.Sign24Increase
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
set_option maxHeartbeats 22000000 in
theorem emitRow (hmc : MemcpyOk) (s : State) (blocks : List (BitVec 8))
    (hb : blocks.length = 3264) (i : Nat) (hi : i < 51) (ptr : BitVec 64) (off0 cap off : Nat)
    (hv : VIo off0 cap (gathered blocks i).length off ptr) (hf : off0+4*1224 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21c848#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (64*i+22))
    (x22 : s.readReg64 (.gpr 22#5) = (s.sp + 688#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((gathered blocks i).length))
    (x20 : s.readReg64 (.gpr 20#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (gathered blocks (i+1)).length off1 ptr1 → t.pc = (if i+1=51 then 0x21c8a8#64 else 0x21c848#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (64*(i+1)+22) →
      t.readReg64 (.gpr 22#5) = (s.sp + 688#64) →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((gathered blocks (i+1)).length) →
      t.readReg64 (.gpr 20#5) = ptr1 → KeepRegsV [21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 688#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4976#64) off0 cap1 ptr1 off1 (gathered blocks (i+1)) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks (i+1)).length)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 688#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4976#64) off0 cap ptr off (gathered blocks i) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks i).length)) ∗ F) post := by
  have room : off0+4*((gathered blocks i).length+24) ≤ 0x1000000 := by
    rw [gathered_len _ hb i (by omega)];omega
  refine Harness.Sha2.Sched.pre_eq ?_ (pushWots hmc s ptr off0 cap off (gathered blocks i) hv room (takeRow blocks i)
    (rowLength _ hb _ hi) ((s.sp + 688#64) + BitVec.ofNat 64 (64*i+22)) (by rw [x22,x19])
    (((s.sp + 688#64) ↦ₛ blocks.take (64*i+22)) ∗
       ((((s.sp + 688#64) + BitVec.ofNat 64 (64*i+22)) + 24#64) ↦ₛ (blocks.drop (64*i+22)).drop 24) ∗ F) target post hpc hrun hal x28 x20 ?_)
  · rw [selectRow _ _ hb i hi];frame_perm
  intro u cap1 ptr1 off1 hv1 up ur ua us ul um ku
  have inc : (gathered blocks (i+1)).length = (gathered blocks i).length+24 := by
    rw [gathered_succ,List.length_append,rowLength _ hb _ hi]
  refine Harness.Sha2.Sched.pre_eq ?_ (advanceRow u i (gathered blocks i).length hi
    (((s.sp + 688#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4976#64) off0 cap1 ptr1 off1 (gathered blocks (i+1)) ∗
       stackFrameAt s.sp 112 ∗ F) target post up ur ua ((ku.1 19#5 (by decide)).trans x19) (by rw [us];exact ((ku.1 22#5 (by decide)).trans x22)) ul ?_)
  · rw [us,gathered_succ,selectRow _ _ hb i hi];frame_perm
  intro t tp tr ta ts t19 t22 tl kt
  rw [us] at t22 ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 (by rw [inc];exact hv1) tp tr ta (ts.trans us)
    t19 t22 (by rw [inc];exact tl) ((kt.1 20#5 (by decide)).trans um)
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [inc];frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem rowsLoop (hmc : MemcpyOk) (blocks : List (BitVec 8)) (hb : blocks.length = 3264)
    (off0 : Nat) (hf : off0+4*1224 ≤ 0x1000000) (r : Nat) :
    ∀ (i : Nat) (s : State) (ptr : BitVec 64) (cap off : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i+r=51 → i<51 → VIo off0 cap (gathered blocks i).length off ptr →
    s.pc = 0x21c848#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (64*i+22) →
      s.readReg64 (.gpr 22#5) = (s.sp + 688#64) →
      s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((gathered blocks i).length) →
      s.readReg64 (.gpr 20#5) = ptr →
    (∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (gathered blocks 51).length off1 ptr1 → t.pc = 0x21c8a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((gathered blocks 51).length) →
      t.readReg64 (.gpr 20#5) = ptr1 → KeepRegsV [21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 688#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4976#64) off0 cap1 ptr1 off1 (gathered blocks 51) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks 51).length)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 688#64) ↦ₛ blocks) ∗
       VMo (s.sp + 4976#64) off0 cap ptr off (gathered blocks i) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 ((gathered blocks i).length)) ∗ F) post := by
  induction r with
  | zero => intro i s ptr cap off F target post c hi;omega
  | succ r ih =>
    intro i s ptr cap off F target post c hi hv hp hr ha x19 x22 x28 x20 next
    refine emitRow hmc s blocks hb i hi ptr off0 cap off hv hf F target post hp hr ha x19 x22 x28 x20 ?_
    intro u cu p ou vi up ur ua us u19 u22 ul um ku
    by_cases done : i+1=51
    · rw [ite_eq_left done] at up
      rw [done] at vi ul ⊢
      exact next u cu p ou vi up ur ua us ul um ku
    · rw [ite_eq_right done] at up
      refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u p cu ou F target post (by omega) (by omega)
        vi up ur ua u19 (by rw [us];exact u22) ul um ?_)
      · rw [us]
      intro t cap1 ptr1 off1 v tp tr ta ts tl tm kt
      refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 v tp tr ta (ts.trans us) tl tm (ku.trans kt))
      rw [us]

end Harness.Sha2.Sign24
