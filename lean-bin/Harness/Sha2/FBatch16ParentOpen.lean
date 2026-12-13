import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentHeight
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

set_option maxHeartbeats 24000000 in
theorem spread (s : State) (h a m : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb78#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Inner s a m 0)
    (v0 : s.readVReg128 0#5 = 0#64 ++ (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 0 16)))
    (next : ∀ t : State, t.pc = 0x21bb8c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Inner t a m 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (c64 c72 c80 c88 c96 c104 c112 c120 : BitVec 64),
      c64 = BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16)) →
      c72 = 0#64 →
      c80 = BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16)) →
      c88 = 0#64 →
      c96 = BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16)) →
      c104 = 0#64 →
      c112 = (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 0 16)) →
      c120 = 0#64 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 64#64) ↦₆₄ c64) ∗
       ((s.sp + 72#64) ↦₆₄ c72) ∗
       ((s.sp + 80#64) ↦₆₄ c80) ∗
       ((s.sp + 88#64) ↦₆₄ c88) ∗
       ((s.sp + 96#64) ↦₆₄ c96) ∗
       ((s.sp + 104#64) ↦₆₄ c104) ∗
       ((s.sp + 112#64) ↦₆₄ c112) ∗
       ((s.sp + 120#64) ↦₆₄ c120) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 64#64) 64 ∗ F) post := by
  have hcode := fBatch16_hasCode
  rw [memRegion_split' (b := (s.sp + 64#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  wp_sym_steps 5
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · obtain ⟨x19, x20, x21, x22, x24, x25, x26, x27, x28, x29⟩ := r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    try simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat,Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    clear hpc hrun hal hcode next r v0
    bv_slice

set_option maxHeartbeats 16000000 in
theorem readyLane (s : State) (d : Info) (i h a m z : Nat) (hu : h < z) (hz : z ≤ 7) (pos : 0 < m) (hm : m ≤ 64) (lim : a+m < 2^32) (base : a = i*2^(z-(h+1)))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 8432#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2*m))
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 8944#64))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1))
    (x29 : s.readReg64 (.gpr 29#5) = 176#64)
    (next : ∀ t : State, t.pc = 0x21bb8c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Inner t a m 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       Pad s.sp d h ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 52#64) 4 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2*m)) ∗
       memRegion (s.sp + 64#64) 64 ∗
       ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (setup s i h a m z hu hz pos hm lim base
    (memRegion (s.sp + 64#64) 64 ∗ ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗ F) target post hpc hrun hal x19 x21 x22 x23 x26 x27 x29 ?_)
  · frame_perm
  intro u up ur ua us ru cu v0
  refine Harness.Sha2.Sched.pre_eq ?_ (spread u h a m
    (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗ F) target post up ur ua ru v0 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct c64 c72 c80 c88 c96 c104 c112 c120 e64 e72 e80 e88 e96 e104 e112 e120
  subst c64 c72 c80 c88 c96 c104 c112 c120
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  simp only [Pad,us]
  frame_perm

end Reduce

end Harness.Sha2.FBatch16
