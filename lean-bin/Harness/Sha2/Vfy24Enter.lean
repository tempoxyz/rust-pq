import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24Entry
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

set_option maxHeartbeats 22000000 in
theorem enter (s : State) (p : _root_.Spec.Params) (v : Profile p) (P msgp ctxp : BitVec 64) (msg ctx : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23389c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = P)
    (x1 : s.readReg64 (.gpr 1#5) = msgp)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (x3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 p.sigBytes)
    (x4 : s.readReg64 (.gpr 4#5) = ctxp)
    (x5 : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length)
    (next : ∀ u : State, u.pc = 0x233910#64 → u.status = .Running → u.spAligned = true → u.sp = (s.sp - 400#64) →
      u.readReg64 (.gpr 0#5) = P →
      u.readReg64 (.gpr 1#5) = msgp →
      u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length →
      u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 p.sigBytes →
      u.readReg64 (.gpr 4#5) = ctxp →
      u.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length →
      u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp →
      u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes →
      u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k →
      u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a →
      u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (p.k*(p.a+1)) →
      u.readReg64 (.gpr 25#5) = 24#64 →
      u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (p.d*p.xmssSigBytes) →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d → calleeSavedVRegs u = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target u
      (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       PrmR P 24 p.m p.h p.d p.hp p.a p.k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 96 ∗
       PrmR P 24 p.m p.h p.d p.hp p.a p.k ∗ F) post := by
  have len := sigSmall p v
  have h := v.valid
  have hd := h.d_le
  have hh := h.hp_le
  have ha := h.a_le
  have hk := Nat.mul_le_mul h.k_le (Nat.add_le_add_right h.a_le 1)
  have hs : p.sigBytes = 24+24*(p.k*(p.a+1))+p.d*((p.hp+51)*24) := by
    rw [Shake.VfySpec.sig_eq p h,v.n]
  have hx : (p.hp+51)*24 = p.xmssSigBytes := by rw [Shake.VfySpec.xmss_eq p h,v.n]
  rw [stackFrameAt_eq_exists_pointsToWords64 s.sp 12,sepExists_sepConj_left]
  refine SepWP.exists_elim fun ws => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun hw => ?_
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,rfl⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11, ws = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] :=
    match ws,hw with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11],_ => ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,rfl⟩
  rw [show s.sp - BitVec.ofNat 64 (8*12) = s.sp - 96#64 from rfl,Shake.Xmss16.saved_words]
  refine Harness.Sha2.Sched.pre_eq ?_ (vchk s P 24 p.m p.h p.d p.hp p.a p.k p.sigBytes
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    F target post hpc hrun hal x0 x3 ?_)
  · simp only [Saved,sepConj_assoc] <;> try frame_perm
  intro u up ur ua us u19 u20 u21 u22 u23 u25 u28 u26 u0 u1 u2 u3 u4 u5 cv
  rw [ite_eq_left hs] at up
  rw [hx] at u20 u26
  exact next u up ur ua us u0 (u1.trans x1) (u2.trans x2) u3 (u4.trans x4) (u5.trans x5)
    u19 u20 u21 u22 u23 u25 u26 u28 cv

end Harness.Sha2.Vfy24
