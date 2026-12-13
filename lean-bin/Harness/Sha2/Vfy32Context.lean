import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Core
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
import Harness.Shake.Vfy16Ok
import Harness.Alloc.GrowOneU8
import Harness.Alloc.DoReserve1
import Harness.MemOpsProof
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Shake
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


open Harness.Shake.Vfy16 (umaddl_ka mulN addN z32 beqN call_withContext)
open Harness.Shake.Xmss16 (Saved)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 32000000 in
/-- No assumption about whether the signature will be accepted. The two
domain-separation bytes make the encoded message nonempty. -/
theorem context (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk) (hw : subroutine_ok Harness.Text.textProg 0x232464#64 Shake.withContextSpec)
    (p : _root_.Spec.Params) (v : Profile p) (P msgp ctxp : BitVec 64) (msg ctx : List (BitVec 8)) (pk sig : List (BitVec 8)) (off : Nat)
    (hpk : pk.length = 64) (hs : sig.length = p.sigBytes)
    (hc : ctx.length < 256) (hm : msg.length < 2^24)
    (budget : off+wcBudget ctx.length msg.length+14500+1800*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233cdc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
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
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (p.k*(p.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = 32#64)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (p.d*p.xmssSigBytes))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (next : ∀ q : State, q.pc = 0x233cbc#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (PrmR P 32 p.m p.h p.d p.hp p.a p.k ∗
       (msgp ↦ₛ msg) ∗
       (ctxp ↦ₛ ctx) ∗
       (0x1244642#64 ↦ₛ pk) ∗
       (0x1244682#64 ↦ₛ sig) ∗
       Constants ∗
       HeapAt off ∗
       memRegion s.sp 336 ∗
       stackFrameAt s.sp 10096 ∗ F) post := by
  have splitW : stackFrameAt s.sp 10096 = stackFrameAt s.sp 224 ∗ stackFrameAt (s.sp - 224#64) 9872 := stackFrameAt_split s.sp 224 9872
  refine setUp s p P msgp ctxp msg ctx _ target post hpc hrun hal x0 x1 x2 x3 x4 x5 x19 x20 x21 x22 x24 x25 x26 x28 ?_
  intro u up ur ua us lr u0 u1 u2 u3 u4 u19 u20 u21 u22 u23 u24 u25 u26 u28 u29 cu
  rw [splitW,memRegion_split' (b := s.sp) (N := 336) (n := 8) (k := 328)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 8#64)) (N := 328) (n := 8) (k := 320)
      (b' := (s.sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 320) (n := 8) (k := 312)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 312) (n := 8) (k := 304)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 304) (n := 24) (k := 280)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 280) (n := 8) (k := 272)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 272) (n := 8) (k := 264)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 264) (n := 8) (k := 256)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 256) (n := 8) (k := 248)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 248) (n := 24) (k := 224)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 224) (n := 8) (k := 216)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 216) (n := 8) (k := 208)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 208) (n := 4) (k := 204)
      (b' := (s.sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 132#64)) (N := 204) (n := 4) (k := 200)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 200) (n := 4) (k := 196)
      (b' := (s.sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 140#64)) (N := 196) (n := 4) (k := 192)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 192) (n := 128) (k := 64)
      (b' := (s.sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 272#64)) (N := 64) (n := 32) (k := 32)
      (b' := (s.sp + 304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (Shake.Vfy16.call_withContext hw u (s.sp + 32#64)
    msgp ctxp msg ctx off hc hm (by omega) (by omega)
    (PrmR P 32 p.m p.h p.d p.hp p.a p.k ∗
       (0x1244642#64 ↦ₛ pk) ∗
       (0x1244682#64 ↦ₛ sig) ∗
       Constants ∗
       stackFrameAt (s.sp - 224#64) 9872 ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 24 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 128 ∗
       memRegion (s.sp + 272#64) 32 ∗
       memRegion (s.sp + 304#64) 32 ∗
       memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 140#64) 4 ∗
       F) 0x233cf4#64 target post up ur ua lr u0 u1 u2 u3 u4 ?_)
  · rw [us];frame_perm
  intro w wp wr wa ws cw cap base last _ _ _ last0
  rw [us] at ws ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (verifyEncoded w hms hmc hcp p v P
    (0x244638#64 + BitVec.ofNat 64 base) (wcBytes msg ctx) pk sig last hpk hs
    (by rw [wcBytes_length];omega) (by rw [wcBytes_length];omega) (by omega)
    ((P ↦₆₄ᵣ BitVec.ofNat 64 32) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       (msgp ↦ₛ msg) ∗
       (ctxp ↦ₛ ctx) ∗
       memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 140#64) 4 ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) (base - off) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (base+(2+ctx.length+msg.length))) (last-(base+(2+ctx.length+msg.length))) ∗
       F) target post wp wr wa
    (cw.1.trans u19) (cw.2.1.trans u20) (cw.2.2.1.trans u21) (cw.2.2.2.1.trans u22) (cw.2.2.2.2.1.trans u23) (cw.2.2.2.2.2.1.trans u24) (cw.2.2.2.2.2.2.1.trans u25) (cw.2.2.2.2.2.2.2.1.trans u26) (cw.2.2.2.2.2.2.2.2.2.1.trans u28) (cw.2.2.2.2.2.2.2.2.2.2.1.trans u29) ?_)
  · rw [ws,splitW,wcBytes_length]
    simp only [PrmR,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro q qp qr qa qs res cq
  rw [ws] at qs
  rw [Shake.Vfy16.wcBytes_eq_spec] at res
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs ?_ (cq.trans ((KeepRegsV.of_calleeSaved (rs := []) (by simp) cw).2.2.trans cu)))
  · refine discard (Q := anyHeap ∗
       (P ↦₆₄ᵣ BitVec.ofNat 64 32) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       (msgp ↦ₛ msg) ∗
       (ctxp ↦ₛ ctx) ∗
       memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 140#64) 4 ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) (base - off) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (base+(2+ctx.length+msg.length))) (last-(base+(2+ctx.length+msg.length)))) ?_
    simp only [sepConj_assoc]
  · rw [_root_.Spec.slhVerify,ite_eq_right (by omega : ¬ ctx.length > 255)]
    exact res

end Harness.Sha2.Vfy32
