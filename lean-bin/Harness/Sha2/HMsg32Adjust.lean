import Harness.Sha2.HMsg32Code
import Harness.Sha2.Grow
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem adjust (s : State) (hmc : MemcpyOk) (abc : List (BitVec 8)) (mlen off : Nat)
    (ha : abc.length = 96) (hp : 0 < mlen) (hl : mlen < 32)
    (hf : off+384 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2244c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = 32#64)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 mlen)
    (x25 : s.readReg64 (.gpr 25#5) = 96#64)
    (x28 : s.readReg64 (.gpr 28#5) = (newPtr1 off))
    (next : ∀ (t : State) (lo c : Nat), t.pc = 0x2244cc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      off ≤ lo → lo ≤ off+128 → c ≤ 256 → 96+mlen ≤ c →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 mlen →
      t.readReg64 (.gpr 25#5) = 96#64 →
      t.readReg64 (.gpr 28#5) = (newPtr1 lo) →
      KeepRegsV [19#5, 20#5, 23#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 120#64) ↦₆₄ (newPtr1 lo)) ∗
       ((s.sp + 128#64) ↦₆₄ 96#64) ∗
       ((newPtr1 lo) ↦ₛ abc) ∗
       memRegion ((newPtr1 lo) + 96#64) (c-96) ∗
       HeapAt (lo+c) ∗
       stackFrameAt s.sp 112 ∗
       memRegion (newPtr1 off) (lo-off) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 112#64) ↦₆₄ 128#64) ∗
       ((s.sp + 120#64) ↦₆₄ (newPtr1 off)) ∗
       ((s.sp + 128#64) ↦₆₄ 96#64) ∗
       ((newPtr1 off) ↦ₛ abc) ∗
       memRegion ((newPtr1 off) + 96#64) 32 ∗
       HeapAt (off+128) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := hMsg32_hasCode
  have pos : BitVec.ofNat 64 mlen ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  wp_sym_steps 2
  rw [show 32#64 = BitVec.ofNat 64 32 from rfl, ult_iff _ _ (by decide) (by omega)]
  simp only [decide_eq_true_eq]
  by_cases grow : 32 < mlen
  · rw [ite_eq_left grow]
    wp_sym_steps 6
    refine Harness.Sha2.Sched.pre_eq ?_ (Buf.double hmc _ (s.sp + 112#64) (newPtr1 off) abc 128 96 mlen (off+128) ha (by decide) (by decide) (by omega) (by omega)
      (((s.sp + 128#64) ↦₆₄ 96#64) ∗
       F) 0x2245ac#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm]; try ac_rfl
    · simp [wp_norm]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro a ap ar aa xas ca
    have as0 : a.sp = s.sp := by simp only [wp_norm, xas]
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState,
      reduceCtorEq, ite_false, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 2
    refine Harness.Sha2.Sched.pre_eq ?_ (next _ (off+128) 256 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm,Nat.add_sub_cancel_left,Nat.reduceSub,BitVec.add_assoc]; try ac_rfl
    · simp [wp_norm]
    · simp [wp_norm,ar]
    · unfold State.spAligned at *;simpa [wp_norm] using aa
    · simp [wp_norm,as0]
    · omega
    · omega
    · omega
    · omega
    · simp only [wp_norm, ca.2.2.2.1, x22]
    · simp [wp_norm]
    · simp [wp_norm]
    · refine ⟨fun r h => ?_,trivial,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · simp only [wp_norm, ca.1]
        · simp only [wp_norm, ca.2.1]
        · simp only [wp_norm, ca.2.2.2.2.1]
        · simp only [wp_norm, ca.2.2.2.2.2.1]
      · simp only [wp_norm, ca.2.2.2.2.2.2.2.2.2.2.2]
  · rw [ite_eq_right grow]
    wp_sym_steps 1
    refine Harness.Sha2.Sched.pre_eq ?_ (next _ off 128 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [Nat.sub_self,Nat.reduceSub,memRegion_zero,emp_sepConj]
    · simp [wp_norm,pos]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · omega
    · omega
    · omega
    · omega
    · exact x22
    · exact x25
    · exact x28
    · exact ⟨fun _ _ => rfl,trivial,rfl⟩

end Harness.Sha2.HMsg32
