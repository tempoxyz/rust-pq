import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Engine
import Harness.Sha2.Sign24Secret
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
arm64_proof_prelude

set_option maxRecDepth 48000 in
set_option maxHeartbeats 55000000 in
theorem feed (s : State) (ptr : BitVec 64) (len : Nat) (v r : Spec.SHA256.State) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cfa4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (ptrR : s.readReg64 (.gpr 20#5) = ptr)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 r.1)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 r.2.1)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 r.2.2.1)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.2.2.1)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 r.2.2.2.2.1)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 r.2.2.2.2.2.1)
    (next : ∀ (t : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8), t.pc = 0x21d0b4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (len+24) → KeepRegsV [18#5, 20#5, 21#5, 24#5, 26#5, 28#5] s t →
      b0 = ((r.1 + v.1)).extractLsb' 24 8 →
      b1 = ((r.1 + v.1)).extractLsb' 16 8 →
      b2 = ((r.1 + v.1)).extractLsb' 8 8 →
      b3 = ((r.1 + v.1)).extractLsb' 0 8 →
      b4 = ((r.2.1 + v.2.1)).extractLsb' 24 8 →
      b5 = ((r.2.1 + v.2.1)).extractLsb' 16 8 →
      b6 = ((r.2.1 + v.2.1)).extractLsb' 8 8 →
      b7 = ((r.2.1 + v.2.1)).extractLsb' 0 8 →
      b8 = ((r.2.2.1 + v.2.2.1)).extractLsb' 24 8 →
      b9 = ((r.2.2.1 + v.2.2.1)).extractLsb' 16 8 →
      b10 = ((r.2.2.1 + v.2.2.1)).extractLsb' 8 8 →
      b11 = ((r.2.2.1 + v.2.2.1)).extractLsb' 0 8 →
      b12 = ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 24 8 →
      b13 = ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 16 8 →
      b14 = ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 8 8 →
      b15 = ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 0 8 →
      b16 = ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 24 8 →
      b17 = ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 16 8 →
      b18 = ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 8 8 →
      b19 = ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 0 8 →
      b20 = ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 24 8 →
      b21 = ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 16 8 →
      b22 = ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 8 8 →
      b23 = ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 0 8 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 320#64) ↦₃₂ v.1) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 (len+24)) ∗
       ((ptr + BitVec.ofNat 64 len) ↦₈ b0) ∗
       (((ptr + BitVec.ofNat 64 len) + 1#64) ↦₈ b1) ∗
       (((ptr + BitVec.ofNat 64 len) + 2#64) ↦₈ b2) ∗
       (((ptr + BitVec.ofNat 64 len) + 3#64) ↦₈ b3) ∗
       (((ptr + BitVec.ofNat 64 len) + 4#64) ↦₈ b4) ∗
       (((ptr + BitVec.ofNat 64 len) + 5#64) ↦₈ b5) ∗
       (((ptr + BitVec.ofNat 64 len) + 6#64) ↦₈ b6) ∗
       (((ptr + BitVec.ofNat 64 len) + 7#64) ↦₈ b7) ∗
       (((ptr + BitVec.ofNat 64 len) + 8#64) ↦₈ b8) ∗
       (((ptr + BitVec.ofNat 64 len) + 9#64) ↦₈ b9) ∗
       (((ptr + BitVec.ofNat 64 len) + 10#64) ↦₈ b10) ∗
       (((ptr + BitVec.ofNat 64 len) + 11#64) ↦₈ b11) ∗
       (((ptr + BitVec.ofNat 64 len) + 12#64) ↦₈ b12) ∗
       (((ptr + BitVec.ofNat 64 len) + 13#64) ↦₈ b13) ∗
       (((ptr + BitVec.ofNat 64 len) + 14#64) ↦₈ b14) ∗
       (((ptr + BitVec.ofNat 64 len) + 15#64) ↦₈ b15) ∗
       (((ptr + BitVec.ofNat 64 len) + 16#64) ↦₈ b16) ∗
       (((ptr + BitVec.ofNat 64 len) + 17#64) ↦₈ b17) ∗
       (((ptr + BitVec.ofNat 64 len) + 18#64) ↦₈ b18) ∗
       (((ptr + BitVec.ofNat 64 len) + 19#64) ↦₈ b19) ∗
       (((ptr + BitVec.ofNat 64 len) + 20#64) ↦₈ b20) ∗
       (((ptr + BitVec.ofNat 64 len) + 21#64) ↦₈ b21) ∗
       (((ptr + BitVec.ofNat 64 len) + 22#64) ↦₈ b22) ∗
       (((ptr + BitVec.ofNat 64 len) + 23#64) ↦₈ b23) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 320#64) ↦₃₂ v.1) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((ptr + BitVec.ofNat 64 len) ↦₈ z0) ∗
       (((ptr + BitVec.ofNat 64 len) + 1#64) ↦₈ z1) ∗
       (((ptr + BitVec.ofNat 64 len) + 2#64) ↦₈ z2) ∗
       (((ptr + BitVec.ofNat 64 len) + 3#64) ↦₈ z3) ∗
       (((ptr + BitVec.ofNat 64 len) + 4#64) ↦₈ z4) ∗
       (((ptr + BitVec.ofNat 64 len) + 5#64) ↦₈ z5) ∗
       (((ptr + BitVec.ofNat 64 len) + 6#64) ↦₈ z6) ∗
       (((ptr + BitVec.ofNat 64 len) + 7#64) ↦₈ z7) ∗
       (((ptr + BitVec.ofNat 64 len) + 8#64) ↦₈ z8) ∗
       (((ptr + BitVec.ofNat 64 len) + 9#64) ↦₈ z9) ∗
       (((ptr + BitVec.ofNat 64 len) + 10#64) ↦₈ z10) ∗
       (((ptr + BitVec.ofNat 64 len) + 11#64) ↦₈ z11) ∗
       (((ptr + BitVec.ofNat 64 len) + 12#64) ↦₈ z12) ∗
       (((ptr + BitVec.ofNat 64 len) + 13#64) ↦₈ z13) ∗
       (((ptr + BitVec.ofNat 64 len) + 14#64) ↦₈ z14) ∗
       (((ptr + BitVec.ofNat 64 len) + 15#64) ↦₈ z15) ∗
       (((ptr + BitVec.ofNat 64 len) + 16#64) ↦₈ z16) ∗
       (((ptr + BitVec.ofNat 64 len) + 17#64) ↦₈ z17) ∗
       (((ptr + BitVec.ofNat 64 len) + 18#64) ↦₈ z18) ∗
       (((ptr + BitVec.ofNat 64 len) + 19#64) ↦₈ z19) ∗
       (((ptr + BitVec.ofNat 64 len) + 20#64) ↦₈ z20) ∗
       (((ptr + BitVec.ofNat 64 len) + 21#64) ↦₈ z21) ∗
       (((ptr + BitVec.ofNat 64 len) + 22#64) ↦₈ z22) ∗
       (((ptr + BitVec.ofNat 64 len) + 23#64) ↦₈ z23) ∗ F) post := by
  have hcode := sign24_hasCode
  have incr : BitVec.ofNat 64 len + 24#64 = BitVec.ofNat 64 (len+24) := (BitVec.ofNat_add ..).symm
  wp_sym_steps 68
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
  all_goals simp only [db0,db8,db16,db24]

end Harness.Sha2.Sign24
