/- Exact bump allocation and SHA-2 calls used by the byte-vector paths. -/
import Harness.Sha2.Mgf1Sha512Ctr
import Harness.Sha2.Sha256FromOk
import Harness.Sha2.Sha512FromOk
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha512CompressOk
import Harness.Alloc.GrowOneU8
import Harness.Alloc.DoReserve1
import Harness.Perm
open Arm64 ProofLib Harness.Alloc Harness.MemOps

namespace Harness.Sha2.Buf

arm64_proof_prelude

/-- An empty u8 vector whose first reservation is larger than the minimum. -/
theorem fresh (hmc : MemcpyOk) (s : State) (v : BitVec 64) (len off : Nat)
    (hl : 8 ≤ len) (hf : off + len ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = 0x21687c#64) (hr : s.status = .Running) (ha : s.spAligned = true)
    (lr : s.readReg64 .lr = ret) (x0 : s.readReg64 .x0 = v)
    (x1 : s.readReg64 .x1 = 0#64) (x2 : s.readReg64 .x2 = BitVec.ofNat 64 len)
    (x3 : s.readReg64 .x3 = 1#64) (x4 : s.readReg64 .x4 = 1#64)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
        ((v ↦₆₄ BitVec.ofNat 64 len) ∗ ((v + 8#64) ↦₆₄ newPtr1 off) ∗
         memRegion (newPtr1 off) len ∗ HeapAt (off+len) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s ((v ↦₆₄ 0#64) ∗ ((v + 8#64) ↦₆₄ 1#64) ∗
      HeapAt off ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have eq : rnc1 0 len 0 = len := by
    unfold rnc1
    rw [ite_eq_left (by omega : 2 * 0 < 0 + len)]
    split <;> omega
  refine Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) s v 1#64 0 0 len off [] rfl
    (by decide) (by omega) (by omega) (by omega) F ret target post
    hp hr ha lr x0 x1 x2 x3 x4 ?_)
  · simp only [pointsToBytes_nil,emp_sepConj]
  intro t tp tr ta ts cs
  refine Sched.pre_eq ?_ (next t tp tr ta ts cs)
  simp only [eq,pointsToBytes_nil,emp_sepConj,Nat.sub_self,memRegion_zero,Nat.sub_zero,BitVec.add_zero]

/-- Reallocate a full byte buffer to append a slice at least as long as the
old buffer. The old allocation is still accounted for. -/
theorem extend (hmc : MemcpyOk) (s : State) (v p : BitVec 64)
    (data : List (BitVec 8)) (len add off : Nat) (hd : data.length = len)
    (h8 : 8 ≤ len) (hle : len ≤ add) (hf : off + (len+add) ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = 0x21687c#64) (hr : s.status = .Running) (ha : s.spAligned = true)
    (lr : s.readReg64 .lr = ret) (x0 : s.readReg64 .x0 = v)
    (x1 : s.readReg64 .x1 = BitVec.ofNat 64 len) (x2 : s.readReg64 .x2 = BitVec.ofNat 64 add)
    (x3 : s.readReg64 .x3 = 1#64) (x4 : s.readReg64 .x4 = 1#64)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
        ((v ↦₆₄ BitVec.ofNat 64 (len+add)) ∗ ((v + 8#64) ↦₆₄ newPtr1 off) ∗
         (newPtr1 off ↦ₛ data) ∗ memRegion (newPtr1 off + BitVec.ofNat 64 len) add ∗
         (p ↦ₛ data) ∗ HeapAt (off+(len+add)) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s ((v ↦₆₄ BitVec.ofNat 64 len) ∗ ((v + 8#64) ↦₆₄ p) ∗
      (p ↦ₛ data) ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have eq : rnc1 len add len = len+add := by
    have hh : (if 2*len < len+add then len+add else 2*len) = len+add := by split <;> omega
    unfold rnc1; rw [hh]; split <;> omega
  refine call_dr1 (dr1_ok hmc) s v p len len add off data hd
    (by omega) (by omega) (by omega) (by omega) F ret target post
    hp hr ha lr x0 x1 x2 x3 x4 ?_
  intro t tp tr ta ts cs
  refine Sched.pre_eq ?_ (next t tp tr ta ts cs)
  simp only [eq,Nat.sub_self,Nat.add_sub_cancel_left,memRegion_zero,emp_sepConj]

theorem adjacent (a b c : Nat) (h : a + b + c ≤ 0x1000000) :
    memRegion (newPtr1 a) (b+c) =
      memRegion (newPtr1 a) b ∗ memRegion (newPtr1 (a+b)) c := by
  rw [memRegion_split _ b c (by omega)]
  simp only [newPtr1, BitVec.ofNat_add, BitVec.add_assoc]

open Harness.Sha2.Sched Harness.Sha2.SF256

theorem call256_with (ro : Bool) (h : subroutine_ok Harness.Text.textProg 0x21a194#64 (sha256FromWith ro)) (s : State)
    (out stp : BitVec 64) (st : List (BitVec 32)) (pre : Nat) (mp : BitVec 64)
    (msg : List (BitVec 8)) (off : Nat)
    (hst : st.length = 8) (hlen : msg.length + pre < 2 ^ 61) (hoff : off + 2048 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a194#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = stp) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 pre)
    (hx3 : s.readReg64 (.gpr 3#5) = mp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ sha256From st pre msg) ∗ (stateMem ro stp st) ∗ (mp ↦ₛ msg) ∗
          KTab ∗ HeapPost off ∗ stackFrameAt s.sp 720 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ (stateMem ro stp st) ∗ (mp ↦ₛ msg) ∗ KTab ∗
        HeapAt off ∗ stackFrameAt s.sp 720 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, stp, st, pre, mp, msg, off)) (F := F) hpc hrun
    hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [sha256FromWith]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hst, hlen, hoff⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [sha256FromWith, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [sha256FromWith, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine Sched.pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [sha256FromWith, sepConj_assoc]

theorem call256 (h : subroutine_ok Harness.Text.textProg 0x21a194#64 sha256FromSpec) (s : State)
    (out stp : BitVec 64) (st : List (BitVec 32)) (pre : Nat) (mp : BitVec 64)
    (msg : List (BitVec 8)) (off : Nat)
    (hst : st.length = 8) (hlen : msg.length + pre < 2 ^ 61) (hoff : off + 2048 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a194#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = stp) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 pre)
    (hx3 : s.readReg64 (.gpr 3#5) = mp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ sha256From st pre msg) ∗ (stp ↦ₛ enc32 st) ∗ (mp ↦ₛ msg) ∗
          KTab ∗ HeapPost off ∗ stackFrameAt s.sp 720 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ (stp ↦ₛ enc32 st) ∗ (mp ↦ₛ msg) ∗ KTab ∗
        HeapAt off ∗ stackFrameAt s.sp 720 ∗ F) post :=
  call256_with false h s out stp st pre mp msg off hst hlen hoff F ret target post hpc hrun hal
    hlr hx0 hx1 hx2 hx3 hx4 hnext

theorem from256 (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x21a194#64 sha256FromSpec :=
  sha256_from_ok (Sched.sched_ok hms hmc) (goU8_ok hmc) (dr1_ok hmc) hmc

theorem from512 (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x221860#64 SF.sha512FromSpec :=
  SF.sf_ok (C512.c512_ok hms hmc) hmc (goU8_ok hmc) (dr1_ok hmc)

theorem iv256 (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x21a194#64 (sha256FromWith true) :=
  sha256_from_with true (Sched.sched_ok hms hmc) (goU8_ok hmc) (dr1_ok hmc) hmc

theorem iv512 (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x221860#64 (SF.sha512FromWith true) :=
  SF.sf_with true (C512.c512_ok hms hmc) hmc (goU8_ok hmc) (dr1_ok hmc)

end Harness.Sha2.Buf
