import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Capacity
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxHeartbeats 25000000 in
theorem makeSpace (s : State) (d : Args) (hmc : MemcpyOk) (start i : Nat) (z : Block)
    (_g : Good d 16) (hi : i < d.k) (full : z.cap < 16*i+16) (ok : RootVec.Ok start 16 (16*i) z) (budget : start + 4*(16*d.k) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216bc4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = 0x216b9c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      ∀ b : Block, RootVec.Ok start 16 (16*i+16) b → Writing t d i b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Packed s.sp d start i b ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Packed s.sp d start i z ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (growArgs s d i z (Packed s.sp d start i z) F
    target post hpc hrun hal r ?_)
  · rfl
  intro u up ur ua us ul u0 u1 u2 u3 u4 ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (RootVec.reserve hmc u (s.sp + 3624#64) (roots d i)
    start (16*i) 16 z ok (by decide) (roots_len ..) full (by omega)
    (((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*i)) ∗ F) 0x216bdc#64 target post up ur ua ul u0 u1 u2 u3 u4 ?_)
  · rw [Packed,us];ac_rfl
  intro v b ob vp vr va vs cv
  have rv : Moving v d i := by
    obtain ⟨u19, u20, u28⟩ := ru
    refine ⟨?_, ?_, ?_⟩
    · rw [cv.1];exact u19
    · rw [cv.2.1,vs];exact u20
    · rw [cv.2.2.2.2.2.2.2.2.2.1];exact u28
  refine Harness.Sha2.Sched.pre_eq ?_ (reloaded v d i b
    (area start (16*i) b (roots d i) ∗ HeapAt b.top ∗ stackFrameAt u.sp 112 ∗ F) target post vp vr va rv ?_)
  · simp only [vs,us,live,header,BitVec.add_assoc,BitVec.reduceAdd];ac_rfl
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us)) b ob rt
    (ct.trans ((KeepRegsV.of_calleeSaved (rs := []) (by simp) cv).2.2.trans cu)))
  simp only [vs,us,Packed,live,header,BitVec.add_assoc,BitVec.reduceAdd];ac_rfl

set_option maxHeartbeats 16000000 in
theorem ensure (s : State) (d : Args) (hmc : MemcpyOk) (start i : Nat) (z : Block)
    (g : Good d 16) (hi : i < d.k) (ok : RootVec.Ok start 16 (16*i) z) (budget : start + 4*(16*d.k) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = 0x216b9c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      ∀ b : Block, RootVec.Ok start 16 (16*i+16) b → Writing t d i b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Packed s.sp d start i b ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Packed s.sp d start i z ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (capacity s d start i z g hi ok
    (((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       area start (16*i) z (roots d i) ∗
       HeapAt z.top ∗
       ((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*i)) ∗
       stackFrameAt s.sp 112 ∗
       F)
    target post hpc hrun hal r ?_)
  · simp only [Packed,live,header,BitVec.add_assoc,BitVec.reduceAdd];ac_rfl
  intro u up ur ua us ru cu
  split at up
  · rename_i full
    refine Harness.Sha2.Sched.pre_eq ?_ (makeSpace u d hmc start i z g hi full ok budget
      F target post up ur ua ru ?_)
    · rw [us];simp only [Packed,live,header,BitVec.add_assoc,BitVec.reduceAdd];ac_rfl
    · rw [us]
      intro t tp tr ta ts b ob rt ct
      exact next t tp tr ta ts b ob rt (ct.trans cu)
  · refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us z (ok.noGrow (by omega)) ru cu)
    simp only [Packed,live,header,BitVec.add_assoc,BitVec.reduceAdd];ac_rfl

end Harness.Sha2.Fpk16
