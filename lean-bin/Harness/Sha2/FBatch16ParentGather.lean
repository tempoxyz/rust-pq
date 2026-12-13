import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentPull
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

set_option maxHeartbeats 12000000 in
theorem pulling (d : Info) (h a m z : Nat) (hm : m ≤ 64) (hmc : MemcpyOk) (l : Nat) :
    ∀ (s : State) (j : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j+l=m → s.pc = (if l = 0 then 0x21bd24#64 else 0x21bd04#64) → s.status = .Running → s.spAligned = true → Cursor s z h m j l →
    (∀ t : State, t.pc = 0x21bd24#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Cursor t z h m m 0 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 240#64) ↦ₛ rows (reduced d h) a m) ∗
       ((s.sp + 9456#64) ↦ₛ rows (node d (h+1)) a m) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9456+16*m)) (16*(128-m)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ rows (reduced d h) a m) ∗
       ((s.sp + 9456#64) ↦ₛ rows (node d (h+1)) a j) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9456+16*j)) (16*(128-j)) ∗ F) post := by
  induction l with
  | zero =>
    intro s j F target post hj hp hr ha r next
    rw [Nat.add_zero] at hj
    subst j
    exact next s hp hr ha rfl r rfl
  | succ l ih =>
    intro s j F target post hj hp hr ha r next
    have h1 : j < m := by omega
    rw [ite_eq_right (by omega : l+1 ≠ 0)] at hp
    rw [splitLeaves _ _ (by omega : j < 128), resultBytes _ _ _ _ _ _ h1]
    refine Harness.Sha2.Sched.pre_eq ?_ (copyHash s d h a m z hmc j l (by omega)
      (((s.sp + 9456#64) ↦ₛ rows (node d (h+1)) a j) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9456+16*(j+1))) (16*(128-(j+1))) ∗
       ((s.sp + 240#64) ↦ₛ (rows (reduced d h) a m).take (64*j+22)) ∗
       (((s.sp + 240#64) + BitVec.ofNat 64 (64*j+22+16)) ↦ₛ (rows (reduced d h) a m).drop (64*j+22+16)) ∗ F)
      target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih u (j+1) F target post (by omega) up ur ua ru ?_)
    · rw [us,rows_inc, pointsToBytes_append,lengthRows _ _ (node_len d _),resultBytes _ _ _ _ _ _ h1]
      rw [show (s.sp + BitVec.ofNat 64 (9456+16*j)) = (s.sp + 9456#64) + BitVec.ofNat 64 (16*j) by rw [BitVec.add_assoc,← BitVec.ofNat_add]]
      frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

theorem discard (sp : BitVec 64) (d : Info) (h a m : Nat) (hm : m ≤ 128) :
    Tier sp d h a m ⊢ memRegion (sp + 9456#64) 2048 := by
  rw [Tier,memRegion_split' (b := (sp + 9456#64)) (N := 2048) (n := 16*m) (k := 16*(128-m))
    (b' := (sp + BitVec.ofNat 64 (9456+16*m))) (by omega) (by rw [BitVec.add_assoc,← BitVec.ofNat_add]) (by decide)]
  exact sepConj_mono_left (pointsToBytes_entails_memRegion_of_length (lengthRows _ _ (node_len d h) _ _))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem harvest (s : State) (d : Info) (h a m z : Nat) (hh : h < 7) (pos : 0 < m) (hm : m ≤ 64)
    (hmc : MemcpyOk) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bce8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 8432#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 8944#64))
    (x29 : s.readReg64 (.gpr 29#5) = 176#64)
    (next : ∀ t : State, t.pc = 0x21bd24#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 26#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1) →
      t.readReg64 (.gpr 29#5) = 176#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 240#64) ↦ₛ rows (reduced d h) a m) ∗
       Tier s.sp d (h+1) a m ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 240#64) ↦ₛ rows (reduced d h) a m) ∗
       Tier s.sp d h (2*a) (2*m) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (select s h m z hh
    (((s.sp + 240#64) ↦ₛ rows (reduced d h) a m) ∗ Tier s.sp d h (2*a) (2*m) ∗ F) target post hpc hrun hal x19 x21 x22 x26 x29 ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine SepWP.weaken_pre ?_ (pulling d h a m z hm hmc m u 0 (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗ F)
    target post (Nat.zero_add _)
    (by rw [ite_eq_right (by omega : m ≠ 0)];exact up) ur ua ru ?_)
  · rw [us,show rows (node d (h+1)) a 0 = [] from rfl,pointsToBytes_nil,emp_sepConj,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    refine Mgf.ent1 (by sep_focus) (discard s.sp d h (2*a) (2*m) (by omega)) ?_
    exact Entails.of_eq (by rw [show 16*128 = 2048 from rfl];frame_perm)
  intro t tp tr ta ts rt ct
  obtain ⟨t19, t20, t21, t22, t23, t24, t25, t26, t27, t29⟩ := rt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    (by rw [← us,← ts];exact t19) t21 t22 t23 (by rw [← us,← ts];exact t26) t27 t29 (ct.trans cu))
  rw [us,Tier];frame_perm

end Reduce

end Harness.Sha2.FBatch16
