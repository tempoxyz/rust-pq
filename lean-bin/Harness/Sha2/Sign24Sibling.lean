import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Append
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

def Local (d : Info) (sp : BitVec 64) : Prop :=
  d.skp = (sp + 392#64) ∧ d.seed = (sp + 496#64) ∧ d.ap = (sp + 688#64)

def Env (d : Info) : SepProp :=
  d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       ThashVals16.Tab2

abbrev Work (sp : BitVec 64) :=
  stackFrameAt sp 20480

theorem splitWork (sp : BitVec 64) (k : Nat) (hk : k ≤ 20480) :
    Work sp = stackFrameAt sp k ∗ stackFrameAt (sp - BitVec.ofNat 64 k) (20480 - k) := by
  show stackFrameAt sp 20480 = _
  conv => lhs; rw [show 20480 = k+(20480-k) by omega]
  exact stackFrameAt_split sp k _ (by omega)

theorem siblingFits (i dig a j : Nat) (hD : dig < 2^a) (f : Fits i a) (hj : j < a) :
    Fits (i*2^(a-j)+(dig/2^j ^^^ 1)) j := by
  apply f.atLevel (by omega)
  exact div_xor_lt dig j (a-j) (by omega) (by rw [Nat.add_sub_of_le (by omega : j ≤ a)];exact hD)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem sibling (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (d : Info) (i dig a : Nat) (j : Nat) (g : Valid d 24) (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a) (hj : j < a) (loc : Local d s.sp)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d0cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 i)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 dig)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (a-j))
    (next : ∀ t : State, t.pc = 0x21d0fc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
       KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Env d ∗
       Work s.sp ∗
       ((s.sp + 4976#64) ↦ₛ FBatch24.node d j (i*2^(a-j)+(dig/2^j ^^^ 1))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Env d ∗
       Work s.sp ∗
       memRegion (s.sp + 4976#64) 24 ∗ F) post := by
  have idx := siblingFits i dig a j hD f hj
  obtain ⟨bound,lift⟩ := idx_lt i dig j (a-j) (by omega) (by rw [Nat.add_sub_of_le (by omega : j ≤ a)];exact hD)
    (by rw [Nat.add_sub_of_le (by omega : j ≤ a)];exact Nat.le_of_lt f)
  have small : dig < 2^32 := Nat.lt_of_lt_of_le hD (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨sk,pk,ap⟩ := loc
  have sz : Fors24.size j ≤ 20480 := by unfold Fors24.size;omega
  have hcode := sign24_hasCode
  wp_sym_steps 4
  rw [lsl_val i (a-j) (by omega) lift,xr_val dig j small (by omega)]
  wp_sym_steps 1
  rw [add_ult _ _ bound]
  simp only [Bool.false_eq_true,ite_false]
  wp_sym_steps 7
  rw [splitWork s.sp _ sz]
  refine Harness.Sha2.Sched.pre_eq ?_ (Fors24.call_fors j (Fors24.fors24_ok hms hmc j) _ d
    (s.sp + 4976#64) (i*2^(a-j)+(dig/2^j ^^^ 1)) g idx (by omega)
    (stackFrameAt (s.sp - BitVec.ofNat 64 (Fors24.size j)) (20480 - (Fors24.size j)) ∗ F) 0x21d0fc#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Env,wp_norm];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [wp_norm,sk,pk,ap,add32_val _ _ bound,swN j (by omega)] <;> try rfl
  intro t tp tr ta ts ct
  have c : CalleeSavedPreserved s t := by simpa only [CalleeSavedPreserved,wp_norm] using ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts) (Signing.saved c))
  rw [splitWork s.sp _ sz]
  simp only [Env,wp_norm];try frame_perm

end Harness.Sha2.Sign24
