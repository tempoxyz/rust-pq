import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Fields
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem asBytes (s : State) (d : Info) (a m j : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b114#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Index s d a m j)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21b1d8#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) →
      t.readReg64 (.gpr 1#5) = d.skp →
      t.readReg64 (.gpr 2#5) = 16#64 →
      Target t d a m j →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 6#32 0 (a+j)).compress) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ List.replicate 22 0#8) ∗ F) post := by
  rw [addrBytes,pts22] at next
  rw [show List.replicate 22 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl,pts22]
  refine fields s d a m j F target post hpc hrun hal r ?_
  intro t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21
  exact next t

set_option maxHeartbeats 16000000 in
theorem copy (s : State) (d : Info) (hmc : MemcpyOk) (a m j : Nat)
    (g : Valid d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b114#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Index s d a m j)
    (next : ∀ t : State, t.pc = 0x21b1d8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Target t d a m j →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 6#32 0 (a+j)).compress) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ d.sk) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ List.replicate 22 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ List.replicate 16 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (asBytes s d a m j ((d.skp ↦ₛ d.sk) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ List.replicate 16 0#8) ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (pointsToBytes_entails_memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*j) + 22#64) (List.replicate 16 0#8)))
    (call_memcpy16 hmc u (s.sp + 240#64 + BitVec.ofNat 64 (64*j) + 22#64) d.skp (d.sk) g.sk
      (Shifts s.sp d ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 6#32 0 (a+j)).compress) ∗
       F) 0x21b1d8#64 target post up ur ua ul u0 u1 u2 ?_))
  · frame_perm
  intro t tp tr ta ts ct _
  have cv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    (saveTarget u t d a m j ru ts ct) (cv.trans cu))
  frame_perm

end Harness.Sha2.FBatch16
