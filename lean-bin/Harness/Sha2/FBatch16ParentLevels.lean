import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentLayer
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
set_option maxRecDepth 16000 in
theorem levels (d : Info) (i z : Nat) (f : Fits i z) (hz : z ≤ 7)
    (hms : MemsetOk) (hmc : MemcpyOk) (l : Nat) :
    ∀ (h : Nat) (s : State) (xs ys : List (BitVec 32)) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    h+l=z → xs.length = 128 → ys.length = 128 →
    s.pc = (if h = z then 0x21bd28#64 else 0x21bb34#64) → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = (s.sp + 8432#64) →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^(z-h)) →
    s.readReg64 (.gpr 22#5) = 3#64 →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
    s.readReg64 (.gpr 26#5) = (s.sp + 8944#64) →
    s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1) →
    s.readReg64 (.gpr 29#5) = 176#64 →
    (∀ (t : State) (xs' ys' : List (BitVec 32)), t.pc = 0x21bd28#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      xs'.length = 128 → ys'.length = 128 →
      SepWP Harness.Text.textProg target t
      (Steady s.sp d i z ∗
       ((s.sp + 8432#64) ↦ₛ enc32 xs') ∗
       ((s.sp + 8944#64) ↦ₛ enc32 ys') ∗
       ((s.sp + 56#64) ↦₆₄ 1#64) ∗
       Tier s.sp d z i 1 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Steady s.sp d i z ∗
       ((s.sp + 8432#64) ↦ₛ enc32 xs) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 ys) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^(z-h))) ∗
       Tier s.sp d h (i*2^(z-h)) (2^(z-h)) ∗ F) post := by
  induction l with
  | zero =>
    intro h s xs ys F target post eq hx hy hp hr ha _ _ _ _ _ _ _ next
    rw [Nat.add_zero] at eq
    subst h
    rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one]
    simp only [ite_true] at hp
    exact next s xs ys hp hr ha rfl rfl hx hy
  | succ l ih =>
    intro h s xs ys F target post eq hx hy hp hr ha x19 x21 x22 x23 x26 x27 x29 next
    let m := 2^(z-(h+1))
    let a := i*m
    have hu : h < z := by omega
    have mpos : 0 < m := Nat.two_pow_pos _
    have ms : m ≤ 64 := Nat.pow_le_pow_right (by decide) (show z-(h+1) ≤ 6 by omega)
    have ma : a + m < 2^32 := f.range hu
    have twice : 2^(z-h) = 2*m := by
      rw [show z-h = z-(h+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    have dbl : i*2^(z-h) = 2*a := by
      rw [twice,Nat.mul_left_comm]
    rw [ite_eq_right (by omega : h ≠ z)] at hp
    rw [twice] at x21
    refine Harness.Sha2.Sched.pre_eq ?_ (layer s d i h a m z xs ys hx hy hu hz mpos ms ma rfl
      hms hmc F target post hp hr ha x19 x21 x22 x23 x26 x27 x29 ?_)
    · rw [Steady,dbl,twice];frame_perm
    intro u up ur ua us u19 u21 u22 u23 u26 u27 u29 cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (h+1) u (patched xs a 0 m) (patched ys a 1 m)
      F target post (by omega) (patchLen hx _ _ _ (by omega)) (patchLen hy _ _ _ (by omega))
      up ur ua (by rw [us];exact u19) u21 u22 u23 (by rw [us];exact u26) u27 u29 ?_)
    · change (Steady u.sp d i z ∗
        ((u.sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((u.sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       ((u.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ Tier u.sp d (h+1) a m ∗ F) = _
      rw [us,Steady];frame_perm
    · rw [us]
      intro t tx ty tp tr ta ts ct hx' hy'
      exact next t tx ty tp tr ta ts (ct.trans cu) hx' hy'

end Reduce

end Harness.Sha2.FBatch16
