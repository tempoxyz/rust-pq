/- A full 128-byte block, with either an immutable IV or a chaining value
written by the preceding compression. Reserve the same stack as sha512_from. -/
import Harness.Sha2.Buf
import Harness.Perm
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.PrfWide
arm64_proof_prelude

theorem block (hms : MemsetOk) (hmc : MemcpyOk) (ro : Bool) (s : State)
    (out ip data : BitVec 64) (st : List (BitVec 64)) (b : List (BitVec 8))
    (hst : st.length = 8) (hb : b.length = 128)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = 0x220dcc#64) (hr : s.status = .Running) (ha : s.spAligned = true)
    (lr : s.readReg64 .lr = ret) (x0 : s.readReg64 .x0 = out) (x1 : s.readReg64 .x1 = ip)
    (x2 : s.readReg64 .x2 = data) (x3 : s.readReg64 .x3 = 128#64)
    (x4 : s.readReg64 .x4 = 0#64)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
        ((out ↦ₛ C512.enc64 (Spec.SHA512.compress st b)) ∗ C512.stateMem ro ip st ∗
         (data ↦ₛ b) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1648 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 64 ∗ C512.stateMem ro ip st ∗ (data ↦ₛ b) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1648 ∗ F) post := by
  have split : stackFrameAt s.sp 1648 = _ := stackFrameAt_split s.sp 1376 272
  rw [split]
  refine Sched.pre_eq ?_ (SF.call_c512_with ro (C512.c512With_ok ro hms hmc) s out ip data st b 0
    (by omega) (by omega) hst (stackFrameAt (s.sp - 1376#64) 272 ∗ F) ret target post
    hp hr ha lr x0 x1 x2 (by rw [hb];exact x3) x4 ?_)
  · rw [show BitVec.ofNat 64 1376 = 1376#64 by rfl,sepConj_assoc]
  intro t tp tr ta ts ct
  refine Sched.pre_eq ?_ (next t tp tr ta ts ct)
  rw [List.drop_zero, List.take_of_length_le (by omega), split,show BitVec.ofNat 64 1376 = 1376#64 by rfl,sepConj_assoc]

end Harness.Sha2.PrfWide
