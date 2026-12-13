import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Message
import Harness.Sha2.Xpk32Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk32Ok
import Harness.Sha2.Kg32Ok
import Harness.Sha2.SeedCtx32Ok
import Harness.Shake.Vfy32Blk
import Harness.Shake.Params16
import Harness.Sha2.HMsg32Ok
import Harness.Shake.Vfy16Main
import Harness.Shake.Xmss16Node
import Harness.Shake.Vfy32Args
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


open Harness.Shake.Vfy16 (umaddl_ka mulN addN z32 beqN call_withContext)
open Harness.Shake.Xmss16 (Saved)
set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 28000000 in
theorem arguments (s : State) (p : _root_.Spec.Params) (v : Profile p) (P pm : BitVec 64) (root msg : List (BitVec 8)) (z56 z64 z72 z80 : BitVec 64)
    (hroot : root.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233cf4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = P)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (p.k*(p.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = 32#64)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (p.d*p.xmssSigBytes))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ u : State, u.pc = 0x2241a0#64 → u.status = .Running → u.spAligned = true → u.sp = s.sp →
      u.readReg64 .lr = 0x233dac#64 →
      u.readReg64 (.gpr 0#5) = (s.sp + 88#64) →
      u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 p.m →
      u.readReg64 (.gpr 2#5) = 0x1244682#64 →
      u.readReg64 (.gpr 3#5) = 0x1244642#64 →
      u.readReg64 (.gpr 4#5) = 0x1244662#64 →
      u.readReg64 (.gpr 5#5) = pm →
      u.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length →
      u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp →
      u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes →
      u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k →
      u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a →
      u.readReg64 (.gpr 23#5) = P →
      u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 p.forsSigBytes →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d →
      u.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes → calleeSavedVRegs u = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target u
      (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       (0x1244662#64 ↦ₛ root) ∗
       ((s.sp + 40#64) ↦₆₄ pm) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
       RootBuf s.sp root ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       (0x1244662#64 ↦ₛ root) ∗
       ((s.sp + 40#64) ↦₆₄ pm) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
       ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗ F) post := by
  have hcode := vfy32_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31,rfl⟩ := Shake.Vfy32.len32 root hroot
  rw [Shake.Vfy32.root32_eq] at next ⊢
  simp only [Shake.Vfy32.Root32,RootBuf] at next ⊢
  wp_sym_steps 5
  have ka := Nat.mul_le_mul v.valid.k_le (Nat.add_le_add_right v.valid.a_le 1)
  have hfs : BitVec.ofNat 64 (p.k*(p.a+1)) * 32#64 = BitVec.ofNat 64 p.forsSigBytes := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, mulN _ _ (by omega),
      Shake.VfySpec.fors_eq,v.n,Nat.mul_comm]
  have hsum : BitVec.ofNat 64 p.forsSigBytes + 32#64 + BitVec.ofNat 64 (p.d*p.xmssSigBytes) =
      BitVec.ofNat 64 p.sigBytes := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addN, addN,form p v]
    congr 1;omega
  simp only [hfs,hsum,bne_self_eq_false,Bool.false_eq_true,ite_false]
  wp_sym_steps 41
  rw [Shake.Vfy16.rootw c0 c1 c2 c3 c4 c5 c6 c7,
    Shake.Vfy16.rootw c8 c9 c10 c11 c12 c13 c14 c15,
    Shake.Vfy16.rootw c16 c17 c18 c19 c20 c21 c22 c23,
    Shake.Vfy16.rootw c24 c25 c26 c27 c28 c29 c30 c31]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Shake.Vfy32.split32 (s.sp + 56#64), pointsToBytes8_eq_pointsTo64,
      pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      show s.sp + 56#64 + 8#64 = s.sp + 64#64 from by bv_omega,
      show s.sp + 56#64 + 16#64 = s.sp + 72#64 from by bv_omega,
      show s.sp + 56#64 + 24#64 = s.sp + 80#64 from by bv_omega]
    simp only [wp_norm]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals simp only [wp_norm] <;> first | assumption | rfl | exact hfs

end Harness.Sha2.Vfy32
