import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24Args
import Harness.Sha2.Vfy24Epi
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk24Ok
import Harness.Sha2.Kg24Ok
import Harness.Sha2.SeedCtx24Ok
import Harness.Shake.Vfy24Blk
import Harness.Shake.Params16
import Harness.Sha2.HMsg24Ok
import Harness.Shake.Vfy16Main
import Harness.Shake.Xmss16Node
import Harness.Shake.Vfy24Args
import Harness.Shake.Vfy24Pro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


open Harness.Shake.Vfy16 (umaddl_ka mulN addN z32 beqN call_withContext)
open Harness.Shake.Xmss16 (Saved)
set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 18000000 in
theorem vchk (s : State) (P : BitVec 64) (n m h d hp a k siglen : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (hn : n = 24) (hd : d < 2 ^ 32) (hhp : hp < 2 ^ 20) (ha : a < 2 ^ 8) (hk : k * (a + 1) < 2 ^ 32)
    (hsl : siglen < 2 ^ 64) (hd' : d * ((hp + 51) * 24) < 2 ^ 40)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23389c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State,
      s'.pc = (if siglen = 24 + 24 * (k * (a + 1)) + d * ((hp + 51) * 24) then 0x233910#64
        else 0x2338ec#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 400#64 →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((hp + 51) * 24) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (k * (a + 1)) →
      s'.readReg64 (.gpr 25#5) = 24#64 →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (d * ((hp + 51) * 24)) →
      s'.readReg64 (.gpr 0#5) = P → s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s'.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen →
      s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) →
      s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 5#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         PrmR P n m h d hp a k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       PrmR P n m h d hp a k ∗ F) post := by
  have hcode := vfy24_hasCode
  subst hn
  simp only [PrmR] at hnext ⊢
  wp_sym_steps 20
  have hX := Shake.Vfy24.xB24 hp hhp
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)) hk
  have hKA := umaddl_ka k a (by omega) hk
  have hD : (hp + 51) * 24 * d < 2 ^ 64 := by rw [Nat.mul_comm]; omega
  have hMulD : BitVec.ofNat 64 ((hp + 51) * 24) * BitVec.ofNat 64 d =
      BitVec.ofNat 64 (d * ((hp + 51) * 24)) := by
    rw [mulN _ _ hD, Nat.mul_comm]
  have hS : BitVec.ofNat 64 (d * ((hp + 51) * 24)) +
      (24#64 + 24#64 * BitVec.ofNat 64 (k * (a + 1))) =
      BitVec.ofNat 64 (24 + 24 * (k * (a + 1)) + d * ((hp + 51) * 24)) := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, mulN 24 _ (by omega),
      addN, addN]
    congr 1; omega
  simp only [z32 a (by omega), z32 k hk32, z32 d hd, z32 hp (by omega), hX, hKA, hMulD, hS]
  rw [beqN siglen _ hsl (by omega)]
  refine Harness.Sha2.Sched.pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, hx3]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]))
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]


theorem setUp (s : State) (p : _root_.Spec.Params) (P msgp ctxp : BitVec 64) (msg ctx : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233910#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = P)
    (x1 : s.readReg64 (.gpr 1#5) = msgp)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (x3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 p.sigBytes)
    (x4 : s.readReg64 (.gpr 4#5) = ctxp)
    (x5 : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (p.k*(p.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = 24#64)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (p.d*p.xmssSigBytes))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (next : ∀ u : State, u.pc = 0x232464#64 → u.status = .Running → u.spAligned = true → u.sp = s.sp →
      u.readReg64 .lr = 0x233928#64 →
      u.readReg64 (.gpr 0#5) = (s.sp + 32#64) →
      u.readReg64 (.gpr 1#5) = msgp →
      u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length →
      u.readReg64 (.gpr 3#5) = ctxp →
      u.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ctx.length →
      u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp →
      u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes →
      u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k →
      u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a →
      u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (p.k*(p.a+1)) →
      u.readReg64 (.gpr 24#5) = P →
      u.readReg64 (.gpr 25#5) = 24#64 →
      u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (p.d*p.xmssSigBytes) →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d →
      u.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes → calleeSavedVRegs u = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target u F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy24_hasCode
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals simp only [wp_norm] <;> first | assumption | rfl

end Harness.Sha2.Vfy24
