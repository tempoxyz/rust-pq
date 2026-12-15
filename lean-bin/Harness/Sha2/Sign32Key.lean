import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Concat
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
import Harness.Shake.Kg32Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Sha2.Vfy32 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

def KeyWords (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : BitVec 16) : SepProp :=
      (0x1244642#64 ↦₁₆ h0) ∗
       (0x1244644#64 ↦₁₆ h1) ∗
       (0x1244646#64 ↦₁₆ h2) ∗
       (0x1244648#64 ↦₁₆ h3) ∗
       (0x124464a#64 ↦₁₆ h4) ∗
       (0x124464c#64 ↦₁₆ h5) ∗
       (0x124464e#64 ↦₁₆ h6) ∗
       (0x1244650#64 ↦₁₆ h7) ∗
       (0x1244652#64 ↦₁₆ h8) ∗
       (0x1244654#64 ↦₁₆ h9) ∗
       (0x1244656#64 ↦₁₆ h10) ∗
       (0x1244658#64 ↦₁₆ h11) ∗
       (0x124465a#64 ↦₁₆ h12) ∗
       (0x124465c#64 ↦₁₆ h13) ∗
       (0x124465e#64 ↦₁₆ h14) ∗
       (0x1244660#64 ↦₁₆ h15)

theorem keyWords_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (0x1244642#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) =
      KeyWords (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) (b25 ++ b24) (b27 ++ b26) (b29 ++ b28) (b31 ++ b30) := by
  simp only [KeyWords, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.reduceAdd, sepConj_assoc]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 25000000 in
theorem keyWords (s : State) (P out pm : BitVec 64) (msg : List (BitVec 8))
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : BitVec 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x223134#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = P)
    (x2 : s.readReg64 (.gpr 2#5) = pm)
    (x3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ t : State, t.pc = 0x223e64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x2231e0#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 288#64) →
      t.readReg64 (.gpr 1#5) = pm →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length →
      t.readReg64 (.gpr 23#5) = P →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 19#5) = 0x1244642#64 →
      t.readReg64 (.gpr 21#5) = pm →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦₆₄ Shake.Kg16.lo4 h0 h1 h2 h3) ∗
       ((s.sp + 264#64) ↦₆₄ Shake.Kg16.lo4 h4 h5 h6 h7) ∗
       ((s.sp + 272#64) ↦₆₄ Shake.Kg16.lo4 h8 h9 h10 h11) ∗
       ((s.sp + 280#64) ↦₆₄ Shake.Kg16.lo4 h12 h13 h14 h15) ∗
       KeyWords h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       KeyWords h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ∗ F) post := by
  have hcode := sign32_hasCode
  unfold KeyWords
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z280 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine SepWP.exists_elim fun z264 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  wp_sym_steps 43
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,KeyWords,Shake.Kg16.lo4,sepConj_assoc]
    try simp only [Shake.Kg32.sw16]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals simp [wp_norm]

theorem readKey (s : State) (P out pm : BitVec 64) (sk msg : List (BitVec 8)) (hsk : sk.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x223134#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = P)
    (x2 : s.readReg64 (.gpr 2#5) = pm)
    (x3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ t : State, t.pc = 0x223e64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x2231e0#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 288#64) →
      t.readReg64 (.gpr 1#5) = pm →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length →
      t.readReg64 (.gpr 23#5) = P →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 19#5) = 0x1244642#64 →
      t.readReg64 (.gpr 21#5) = pm →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦ₛ sk) ∗
       (0x1244642#64 ↦ₛ sk) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 256#64) 32 ∗
       (0x1244642#64 ↦ₛ sk) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,rfl⟩ := Shake.Kg32.len32 sk hsk
  rw [keyWords_eq,memRegion_split' (b := (s.sp + 256#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 264#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 272#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (keyWords s P out pm msg (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) (b25 ++ b24) (b27 ++ b26) (b29 ++ b28) (b31 ++ b30)
    F target post hpc hrun hal x0 x1 x2 x3 ?_)
  · frame_perm
  intro t tp tr ta ts tlr t0 t1 t2 t23 t22 t19 t21 t20 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts tlr t0 t1 t2 t23 t22 t19 t21 t20 kt)
  rw [keyWords_eq,Shake.Kg32.split32 (s.sp + 256#64)]
  simp only [pointsTo64_eq_pointsToBytes,Shake.Kg16.gather_hw,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

end Harness.Sha2.Sign32
