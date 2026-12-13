import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16IRun
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem xorWord (x : BitVec 8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x ^^^ 92#64) = BitVec.setWidth 32 (x ^^^ 92#8) := by bv_slice

theorem reload (b : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 b)) = BitVec.setWidth 64 b := by bv_slice

theorem xorReg (x : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x ^^^ 92#8)) = BitVec.zeroExtend 64 (x ^^^ 92#8) := by bv_slice

set_option maxHeartbeats 34000000 in
theorem feed (s : State) (p : BitVec 64) (len : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (r : Spec.SHA256.State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215818#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = BitVec.zeroExtend 64 b5)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.zeroExtend 64 b4)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.zeroExtend 64 b3)
    (x3 : s.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 b2)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.zeroExtend 64 b1)
    (x10 : s.readReg64 (.gpr 10#5) = BitVec.zeroExtend 64 b13)
    (x11 : s.readReg64 (.gpr 11#5) = BitVec.zeroExtend 64 b12)
    (x12 : s.readReg64 (.gpr 12#5) = BitVec.zeroExtend 64 b11)
    (x13 : s.readReg64 (.gpr 13#5) = BitVec.zeroExtend 64 b10)
    (x14 : s.readReg64 (.gpr 14#5) = BitVec.zeroExtend 64 b9)
    (x15 : s.readReg64 (.gpr 15#5) = BitVec.zeroExtend 64 b0)
    (x16 : s.readReg64 (.gpr 16#5) = BitVec.zeroExtend 64 b8)
    (x17 : s.readReg64 (.gpr 17#5) = BitVec.zeroExtend 64 b7)
    (x18 : s.readReg64 (.gpr 18#5) = BitVec.zeroExtend 64 b6)
    (x20 : s.readReg64 (.gpr 20#5) = 16#64)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 r.2.1)
    (x7 : s.readReg64 (.gpr 7#5) = BitVec.setWidth 64 r.2.2.2.2.2.1)
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (hr : I.RegsC s r)
    (next : ∀ t : State, t.pc = 0x21a194#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x215908#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 112#64) →
      t.readReg64 (.gpr 2#5) = 64#64 →
      t.readReg64 (.gpr 3#5) = p →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16+len) →
      t.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (b2 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (b9 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 25#5) = BitVec.zeroExtend 64 (b10 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (b11 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (b12 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 21#5) = BitVec.zeroExtend 64 (b13 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 (b14 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (b15 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 22#5) = 0x200708#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       ((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       ((s.sp + 112#64) ↦₃₂ (r.1 + 0x6a09e667#32)) ∗
       ((s.sp + 116#64) ↦₃₂ (r.2.1 + 0xbb67ae85#32)) ∗
       ((s.sp + 120#64) ↦₃₂ (r.2.2.1 + 0x3c6ef372#32)) ∗
       ((s.sp + 124#64) ↦₃₂ (r.2.2.2.1 + 0xa54ff53a#32)) ∗
       ((s.sp + 128#64) ↦₃₂ (r.2.2.2.2.1 + 0x510e527f#32)) ∗
       ((s.sp + 132#64) ↦₃₂ (r.2.2.2.2.2.1 + 0x9b05688c#32)) ∗
       ((s.sp + 136#64) ↦₃₂ (r.2.2.2.2.2.2.1 + 0x1f83d9ab#32)) ∗
       ((s.sp + 140#64) ↦₃₂ (r.2.2.2.2.2.2.2 + 0x5be0cd19#32)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       memRegion (s.sp + 8#64) 4 ∗
       memRegion (s.sp + 12#64) 4 ∗
       memRegion (s.sp + 16#64) 4 ∗
       memRegion (s.sp + 20#64) 4 ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 28#64) 4 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 116#64) 4 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗ F) post := by
  have hcode := prfMsg16_hasCode
  obtain ⟨ha, _, hc, hd, he, _, hg, hh⟩ := hr
  simp only [memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z140 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z132 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z124 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z116 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z36 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z28 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z20 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z12 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  wp_sym_steps 60
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,xorWord]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · rw [BitVec.ofNat_add];simp [wp_norm]
  all_goals simp only [wp_norm,reload,xorWord,xorReg,x22]


end Harness.Sha2.PrfMsg16
