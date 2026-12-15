import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Randomizer
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy32Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Sha2.Vfy32 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
theorem message (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (p : Spec.Params) (v : Profile p)
    (P out pm : BitVec 64) (r pk root msg : List (BitVec 8)) (off : Nat)
    (hpk : pk.length = 32) (hroot : root.length = 32) (hr : r.length = 32)
    (hm : 0 < msg.length) (hf : off+10000 ≤ 0x1000000) (hml : msg.length < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2231e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x23 : s.readReg64 (.gpr 23#5) = P)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x19 : s.readReg64 (.gpr 19#5) = 0x1244642#64)
    (x21 : s.readReg64 (.gpr 21#5) = pm)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ (t : State) (cap lo : Nat) (md : BitVec 64), lo ≤ off+5000 →
      t.pc = 0x223200#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = P →
      t.readReg64 (.gpr 22#5) = out → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦ₛ r) ∗
       (0x1244682#64 ↦ₛ pk) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       HeapAt lo ∗
       Work s.sp ∗
       ((s.sp + 328#64) ↦₆₄ md) ∗
       ((s.sp + 336#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (md ↦ₛ (Spec.Hmsg p r pk root msg)) ∗
       ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 320#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       (0x12446a2#64 ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       memRegion (s.sp + 320#64) 24 ∗
       ((s.sp + 288#64) ↦ₛ r) ∗
       (0x1244682#64 ↦ₛ pk) ∗
       (0x12446a2#64 ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       HeapAt off ∗
       Work s.sp ∗ F) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 8
  refine Harness.Sha2.Sched.pre_eq ?_ (Vfy32.callMessage hms hmc _ p v (s.sp + 320#64) (s.sp + 288#64)
    0x1244682#64 0x12446a2#64 pm r pk root msg off hpk hroot hr hm hml hf
    (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗ stackFrameAt (s.sp - BitVec.ofNat 64 2048) (20480 - 2048) ∗ F) 0x223200#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [splitWork _ 2048 (by decide)]
    simp only [State.sp_setPC,State.sp_writeReg64,reduceCtorEq,ite_false]
    frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct cap md lo budget
  have kt := Signing.saved ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap lo md budget tp tr ta ?_ ?_ ?_ ?_)
  · rw [splitWork _ 2048 (by decide)]
    simp only [State.sp_setPC,State.sp_writeReg64,reduceCtorEq,ite_false,BitVec.add_assoc,BitVec.reduceAdd]
    frame_perm
  · simpa only [wp_norm] using ts
  · simp only [kt.1 23#5 (by decide),wp_norm,x23]
  · simp only [kt.1 22#5 (by decide),wp_norm,x22]
  · exact kt.2.2

end Harness.Sha2.Sign32
