import Harness.Sha2.Vfy16Code
import Harness.Sha2.Vfy16Message
import Harness.Sha2.Xpk16Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk16Ok
import Harness.Sha2.Kg16Ok
import Harness.Sha2.SeedCtx16Ok
import Harness.Shake.Vfy16Blk
import Harness.Shake.Params16
import Harness.Sha2.HMsg16Ok
import Harness.Shake.Vfy16Main
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


open Harness.Shake.Vfy16 (umaddl_ka mulN addN z32 beqN call_withContext)
open Harness.Shake.Xmss16 (Saved)
set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 28000000 in
theorem arguments (s : State) (p : _root_.Spec.Params) (v : Profile p) (P pm : BitVec 64) (root msg : List (BitVec 8)) (z56 z64 : BitVec 64) (z48 z52 z76 : BitVec 32)
    (hroot : root.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2335ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (p.k*(p.a+1)))
    (x24 : s.readReg64 (.gpr 24#5) = 16#64)
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (p.d*p.xmssSigBytes))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ u : State, u.pc = 0x215d24#64 → u.status = .Running → u.spAligned = true → u.sp = s.sp →
      u.readReg64 .lr = 0x233614#64 →
      u.readReg64 (.gpr 0#5) = (s.sp + 120#64) →
      u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 p.m →
      u.readReg64 (.gpr 2#5) = 0x1244662#64 →
      u.readReg64 (.gpr 3#5) = 0x1244642#64 →
      u.readReg64 (.gpr 4#5) = 0x1244652#64 →
      u.readReg64 (.gpr 5#5) = pm →
      u.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length →
      u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp →
      u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes →
      u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k →
      u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a →
      u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes →
      u.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (root[11]! ++ root[10]!) →
      u.readReg64 (.gpr 25#5) = P →
      u.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (root[9]! ++ root[8]!) →
      u.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (root[15]! ++ root[14]!) →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d →
      u.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes → calleeSavedVRegs u = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target u
      (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       (0x1244652#64 ↦ₛ root) ∗
       ((s.sp + 104#64) ↦₆₄ pm) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (root[5]! ++ root[4]!)) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (root[7]! ++ root[6]!)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (root[1]! ++ root[0]!)) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (root[3]! ++ root[2]!)) ∗
       ((s.sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (root[13]! ++ root[12]!)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       (0x1244652#64 ↦ₛ root) ∗
       ((s.sp + 104#64) ↦₆₄ pm) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
       ((s.sp + 48#64) ↦₃₂ z48) ∗
       ((s.sp + 52#64) ↦₃₂ z52) ∗
       ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 76#64) ↦₃₂ z76) ∗ F) post := by
  have hcode := vfy16_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,rfl⟩ := Shake.Climb16.len16 root hroot
  rw [Shake.Vfy16.root16_bytes] at next ⊢
  simp only [Shake.Vfy16.Root16,List.getElem!_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at next ⊢
  wp_sym_steps 5
  have ka := Nat.mul_le_mul v.valid.k_le (Nat.add_le_add_right v.valid.a_le 1)
  have hfs : BitVec.ofNat 64 (p.k*(p.a+1)) * 16#64 = BitVec.ofNat 64 p.forsSigBytes := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, mulN _ _ (by omega),
      Shake.VfySpec.fors_eq,v.n,Nat.mul_comm]
  have hsum : BitVec.ofNat 64 p.forsSigBytes + 16#64 + BitVec.ofNat 64 (p.d*p.xmssSigBytes) =
      BitVec.ofNat 64 p.sigBytes := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addN, addN,form p v]
    congr 1;omega
  simp only [hfs,hsum,bne_self_eq_false,Bool.false_eq_true,ite_false]
  wp_sym_steps 21
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals simp only [wp_norm] <;> first | assumption | rfl | exact hfs

end Harness.Sha2.Vfy16
