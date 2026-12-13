import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Internal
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

set_option maxRecDepth 36000 in
set_option maxHeartbeats 32000000 in
theorem verifyEncoded (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk) (p : _root_.Spec.Params) (v : Profile p)
    (P pm : BitVec 64) (msg pk sig : List (BitVec 8)) (off : Nat)
    (hpk : pk.length = 64) (hs : sig.length = p.sigBytes)
    (hm0 : 0 < msg.length) (hml : msg.length < 2^32) (budget : off+14500+1800*p.d ≤ 0x1000000)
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
    (next : ∀ q : State, q.pc = 0x233cbc#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.slhVerifyInternal p msg sig pk then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Constants ∗
       ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       (0x1244642#64 ↦ₛ pk) ∗
       (0x1244682#64 ↦ₛ sig) ∗
       ((s.sp + 40#64) ↦₆₄ pm) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s.sp 10096 ∗
       HeapAt off ∗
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
       memRegion (s.sp + 304#64) 32 ∗ F) post := by
  have len := form p v
  have small := sigSmall p v
  rw [← sepConj_assoc (0x1244642#64 ↦ₛ pk) (0x1244682#64 ↦ₛ sig), splitInputs p v pk sig hpk hs]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z132 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (internal s hms hmc hcp p v P pm z0
    (sig.take 32) (pk.take 32) ((pk.drop 32).take 32) msg ((sig.drop 32).take p.forsSigBytes) (sig.drop (32+p.forsSigBytes)) off
    z16 z24 z112 z120 z128 z132 z136 z56 z64 z72 z80
    (by simp only [List.length_take];omega) hm0 hml
    (by simp only [List.length_take];omega) (by simp only [List.length_take,List.length_drop];omega)
    (by rw [List.length_drop];omega) (by rw [List.length_drop];omega)
    (by simp only [List.length_take,List.length_drop];omega) budget
    F target post hpc hrun hal x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 ?_)
  · simp only [Constants,sepConj_assoc];frame_perm
  intro q qp qr qa qs res cq
  refine next q qp qr qa qs ?_ cq
  rw [verdict_spec p v msg sig pk hs]
  exact res

end Harness.Sha2.Vfy32
