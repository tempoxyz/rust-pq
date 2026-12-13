import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentSeed
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude


namespace Path


/-- The innermost loop advances a byte pointer in the signature, a
64-byte SHA-256 lane, a 16-byte node, and a 4-byte counter in lockstep. -/
def Lane (s : State) (d : Args) (j i : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.start 16 i+31+16*j) ∧
  s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64*i) ∧
  s.readReg64 (.gpr 21#5) = (s.sp + 2784#64) ∧
  s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (16*i) ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)) ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k) ∧
  s.readReg64 (.gpr 27#5) = (s.sp + 544#64) ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (4*i)

set_option maxHeartbeats 32000000 in
theorem levelShift (s : State) (d : Args) (j : Nat) (z352 z360 : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216d84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Header s d j)
    (next : ∀ t : State, t.pc = 0x216db4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j 0 → calleeSavedVRegs t = calleeSavedVRegs s → t.readVReg128 0#5 = 0#64 ++ (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 0 16)) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 352#64) ↦₆₄ z352) ∗
       ((s.sp + 360#64) ↦₆₄ z360) ∗ F) post := by
  have hcode := fpk16_hasCode
  have hk := g.km
  have h1 := g.kp
  have nz : BitVec.ofNat 32 d.k ≠ 0#32 := by
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  obtain ⟨x21, x24, x25, x27, x28, x29, x19, x20, x22⟩ := r
  have one : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j+1) := by rw [BitVec.ofNat_add]
  have lo : BitVec.setWidth 32 (BitVec.ofNat 64 (j+1)) = BitVec.ofNat 32 (j+1) := by
    rw [BitVec.setWidth_ofNat_of_le (by decide)]
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,Args.start] <;> first | assumption | bv_omega
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    try simp only [lo,Vec.rvbe]
    try simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,List.nil_append,List.cons_append,Nat.reduceMul]
    clear hpc hrun hal hcode next x21 x24 x25 x27 x28 x29 x19 x20 x22 nz hk h1 g one lo
    bv_slice

end Path

end Harness.Sha2.Fpk16
