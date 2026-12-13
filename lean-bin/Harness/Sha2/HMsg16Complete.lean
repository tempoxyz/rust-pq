import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Adjust
import Harness.Sha2.HMsg16Suffix
import Harness.Sha2.Release
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem complete (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (pm : BitVec 64) (abc msg : List (BitVec 8)) (off : Nat)
    (ha : abc.length = 48) (hp : 0 < msg.length) (hl : msg.length < 16)
    (hf : off+2240 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216314#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = 16#64)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x25 : s.readReg64 (.gpr 25#5) = 48#64)
    (x26 : s.readReg64 (.gpr 26#5) = (newPtr1 off))
    (next : ∀ t : State, t.pc = 0x21634c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 176#64) 24 ∗
       (pm ↦ₛ msg) ∗
       ((s.sp + 112#64) ↦ₛ Spec.sha256 (abc ++ msg)) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       Buf.spent off 1216 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 176#64) ↦₆₄ 64#64) ∗
       ((s.sp + 184#64) ↦₆₄ (newPtr1 off)) ∗
       ((s.sp + 192#64) ↦₆₄ 48#64) ∗
       ((newPtr1 off) ↦ₛ abc) ∗
       memRegion ((newPtr1 off) + 48#64) 16 ∗
       HeapAt (off+64) ∗
       stackFrameAt s.sp 112 ∗
       (pm ↦ₛ msg) ∗
       memRegion (s.sp + 112#64) 32 ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt (s.sp - 112#64) 608 ∗ F) post := by
  refine adjust s hmc abc msg.length off ha hp hl (by omega) _ target post hpc hrun hal x8 x22 x25 x26 ?_
  intro u lo c up ur ua us h0 h1 h2 h3 u22 u25 ud ku
  have comp : msg.length ≤ c-48 := by omega
  have split := memRegion_split_le (newPtr1 lo + 48#64) msg.length (c-48) comp (by omega)
  rw [show newPtr1 lo + 48#64 + BitVec.ofNat 64 msg.length =
      newPtr1 lo + BitVec.ofNat 64 (48 + msg.length) from by rw [BitVec.ofNat_add,BitVec.add_assoc],
      show c-48-msg.length = c-(48+msg.length) by omega] at split
  rw [split]
  refine Harness.Sha2.Sched.pre_eq ?_ (suffix u hms hmc pm (newPtr1 lo) abc msg (lo+c) ha hl (by omega)
    (((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 184#64) ↦₆₄ (newPtr1 lo)) ∗
       ((s.sp + 192#64) ↦₆₄ 48#64) ∗
     memRegion (newPtr1 off) (lo-off) ∗
     memRegion (newPtr1 lo + BitVec.ofNat 64 (48+msg.length)) (c-(48+msg.length)) ∗ F)
    target post up ur ua u22 ((ku.1 23#5 (by decide)).trans x23) u25 ud ?_)
  · rw [us,show stackFrameAt s.sp 720 = _ from stackFrameAt_split s.sp 112 608]; frame_perm
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) ((KeepRegsV.mono (rs' := [19#5, 20#5, 24#5]) (by decide) ku).trans kt))
  rw [us]
  rw [show SF256.HeapPost (lo+c) = SF.HeapPost (lo+c) from rfl]
  refine Mgf.ent1 (by sep_focus) (Buf.finishPrefix off lo c 1216 (abc ++ msg)
    (48+msg.length) h0 (by rw [List.length_append,ha]) h3 (by omega) (by omega)) ?_
  have hc := Mgf.cells24 (s.sp + 176#64) (BitVec.ofNat 64 c) (newPtr1 lo) 48#64
  simp only [BitVec.add_assoc s.sp,BitVec.reduceAdd] at hc
  refine Mgf.ent1 (A := ((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 184#64) ↦₆₄ (newPtr1 lo)) ∗
       ((s.sp + 192#64) ↦₆₄ 48#64)) (by sep_focus)
    hc ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
