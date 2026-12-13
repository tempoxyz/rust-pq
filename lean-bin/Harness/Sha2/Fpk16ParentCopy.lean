import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Rows
import Harness.Sha2.Fpk16Moves
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.SkBlocks16
arm64_proof_prelude


namespace Path

/-- Except on entry to the first out-of-line copy, x19/x20/x22
already hold the state for the level test at the loop latch. -/
def Pull (s : State) (d : Args) (j i : Nat) : Prop :=
  s.readReg64 (.gpr 21#5) = (s.sp + 2784#64) ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)) ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k) ∧
  s.readReg64 (.gpr 27#5) = (s.sp + 544#64) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k ∧
  (i ≠ 1 → s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (j+1) ∧
  s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (31+16*j))

def Copy (i : Nat) (pc cont out slot : BitVec 64) : Prop :=
  ∀ (d : Args) (j : Nat) (_ : Good d 16) (_ : i < d.k) (_ : MemcpyOk) (s : State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true → Pull s d j i →
    (∀ t : State, t.pc = (if i+1 = d.k then out else cont) → t.status = .Running →
      t.spAligned = true → t.sp = s.sp → Pull t d j (i+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i (j+1)) ∗
       ((s.sp + BitVec.ofNat 64 (544+64*i+22)) ↦ₛ atNode d i (j+1)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + slot) ↦₆₄ (s.sp + BitVec.ofNat 64 (3064+16*i))) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + BitVec.ofNat 64 (3064+16*i)) 16 ∗
       ((s.sp + BitVec.ofNat 64 (544+64*i+22)) ↦ₛ atNode d i (j+1)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + slot) ↦₆₄ (s.sp + BitVec.ofNat 64 (3064+16*i))) ∗ F) post

set_option hygiene false in
macro "copyParentAt " i:num " from " slot:term " returning " pc:term " check " k:num : tactic => `(tactic| (
  intro d j g hi hmc s F target post hpc hrun hal r next
  have hcode := fpk16_hasCode
  have hk := g.km
  obtain ⟨x21,x24,x25,x27,x28,x29,r0⟩ := r
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy16 hmc _
    (s.sp + BitVec.ofNat 64 (3064+16*$i)) (s.sp + BitVec.ofNat 64 (544+64*$i+22)) (atNode d $i (j+1)) (atNode_len ..)
    (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + $slot) ↦₆₄ (s.sp + BitVec.ofNat 64 (3064+16*$i))) ∗
       F) $pc target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu _
  have uS : u.sp = s.sp := by simp only [wp_norm,us]
  have u21 : u.readReg64 (.gpr 21#5) = (s.sp + 2784#64) := by simp [wp_norm,cu.2.2.1,x21]
  have u24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)) := by simp [wp_norm,cu.2.2.2.2.2.1,x24]
  have u25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k) := by simp [wp_norm,cu.2.2.2.2.2.2.1,x25]
  have u27 : u.readReg64 (.gpr 27#5) = (s.sp + 544#64) := by simp [wp_norm,cu.2.2.2.2.2.2.2.2.1,x27]
  have u28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k := by simp [wp_norm,cu.2.2.2.2.2.2.2.2.2.1,x28]
  have u29 : u.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k := by simp [wp_norm,cu.2.2.2.2.2.2.2.2.2.2.1,x29]
  wp_sym_steps $k
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm,Shake.Fpk16.tr64,Shake.Fpk24.w32_of d.k (by omega)]
    first | omega | (simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNatLT]; split <;> split <;> first | rfl | omega)
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm,uS]
  · refine ⟨?_,?_,?_,?_,?_,?_,fun _ => ?_⟩
    all_goals try (simp [wp_norm,uS,u21,u24,u25,u27,u28,u29,Shake.Fpk16.w64_of32 d.k (by omega)];done)
    all_goals
      obtain ⟨x19,x20,x22⟩ := r0 (by decide)
      simp [wp_norm,cu.1,cu.2.1,cu.2.2.2.1,x19,x20,x22]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2))

theorem copy1 : Copy 1 0x217008#64 0x217028#64 0x216d78#64 0x150#64 := by
  copyParentAt 1 from 0x150#64 returning 0x217018#64 check 4
theorem copy2 : Copy 2 0x217028#64 0x217040#64 0x216d78#64 0x140#64 := by
  copyParentAt 2 from 0x140#64 returning 0x217038#64 check 2
theorem copy3 : Copy 3 0x217040#64 0x217058#64 0x216d78#64 0x118#64 := by
  copyParentAt 3 from 0x118#64 returning 0x217050#64 check 2
theorem copy4 : Copy 4 0x217058#64 0x217070#64 0x216d78#64 0x100#64 := by
  copyParentAt 4 from 0x100#64 returning 0x217068#64 check 2
theorem copy5 : Copy 5 0x217070#64 0x217088#64 0x216d78#64 0xf8#64 := by
  copyParentAt 5 from 0xf8#64 returning 0x217080#64 check 2
theorem copy6 : Copy 6 0x217088#64 0x2170a0#64 0x216d78#64 0xf0#64 := by
  copyParentAt 6 from 0xf0#64 returning 0x217098#64 check 2
theorem copy7 : Copy 7 0x2170a0#64 0x2170b8#64 0x216d78#64 0xe8#64 := by
  copyParentAt 7 from 0xe8#64 returning 0x2170b0#64 check 2
theorem copy8 : Copy 8 0x2170b8#64 0x2170d0#64 0x216d78#64 0xe0#64 := by
  copyParentAt 8 from 0xe0#64 returning 0x2170c8#64 check 2
theorem copy9 : Copy 9 0x2170d0#64 0x2170e8#64 0x216d78#64 0xd8#64 := by
  copyParentAt 9 from 0xd8#64 returning 0x2170e0#64 check 2
theorem copy10 : Copy 10 0x2170e8#64 0x217100#64 0x216d78#64 0xd0#64 := by
  copyParentAt 10 from 0xd0#64 returning 0x2170f8#64 check 2
theorem copy11 : Copy 11 0x217100#64 0x217118#64 0x216d78#64 0xc8#64 := by
  copyParentAt 11 from 0xc8#64 returning 0x217110#64 check 2
theorem copy12 : Copy 12 0x217118#64 0x217130#64 0x216d78#64 0xc0#64 := by
  copyParentAt 12 from 0xc0#64 returning 0x217128#64 check 2
theorem copy13 : Copy 13 0x217130#64 0x217148#64 0x216d78#64 0xb8#64 := by
  copyParentAt 13 from 0xb8#64 returning 0x217140#64 check 2
theorem copy14 : Copy 14 0x217148#64 0x217160#64 0x216d78#64 0xb0#64 := by
  copyParentAt 14 from 0xb0#64 returning 0x217158#64 check 2
theorem copy15 : Copy 15 0x217160#64 0x217178#64 0x216d78#64 0xa8#64 := by
  copyParentAt 15 from 0xa8#64 returning 0x217170#64 check 2
theorem copy16 : Copy 16 0x217178#64 0x217190#64 0x216d78#64 0xa0#64 := by
  copyParentAt 16 from 0xa0#64 returning 0x217188#64 check 2
theorem copy17 : Copy 17 0x217190#64 0x2171a8#64 0x217368#64 0x98#64 := by
  copyParentAt 17 from 0x98#64 returning 0x2171a0#64 check 2
theorem copy18 : Copy 18 0x2171a8#64 0x2171c4#64 0x217368#64 0x90#64 := by
  copyParentAt 18 from 0x90#64 returning 0x2171b8#64 check 3
theorem copy19 : Copy 19 0x2171c4#64 0x2171e0#64 0x217368#64 0x88#64 := by
  copyParentAt 19 from 0x88#64 returning 0x2171d4#64 check 3
theorem copy20 : Copy 20 0x2171e0#64 0x2171fc#64 0x217368#64 0x80#64 := by
  copyParentAt 20 from 0x80#64 returning 0x2171f0#64 check 3
theorem copy21 : Copy 21 0x2171fc#64 0x217218#64 0x217368#64 0x78#64 := by
  copyParentAt 21 from 0x78#64 returning 0x21720c#64 check 3
theorem copy22 : Copy 22 0x217218#64 0x217234#64 0x217368#64 0x70#64 := by
  copyParentAt 22 from 0x70#64 returning 0x217228#64 check 3
theorem copy23 : Copy 23 0x217234#64 0x217250#64 0x217368#64 0x68#64 := by
  copyParentAt 23 from 0x68#64 returning 0x217244#64 check 3
theorem copy24 : Copy 24 0x217250#64 0x21726c#64 0x217368#64 0x60#64 := by
  copyParentAt 24 from 0x60#64 returning 0x217260#64 check 3
theorem copy25 : Copy 25 0x21726c#64 0x217288#64 0x217368#64 0x58#64 := by
  copyParentAt 25 from 0x58#64 returning 0x21727c#64 check 3
theorem copy26 : Copy 26 0x217288#64 0x2172a4#64 0x217368#64 0x50#64 := by
  copyParentAt 26 from 0x50#64 returning 0x217298#64 check 3
theorem copy27 : Copy 27 0x2172a4#64 0x2172c0#64 0x217368#64 0x48#64 := by
  copyParentAt 27 from 0x48#64 returning 0x2172b4#64 check 3
theorem copy28 : Copy 28 0x2172c0#64 0x2172dc#64 0x217368#64 0x38#64 := by
  copyParentAt 28 from 0x38#64 returning 0x2172d0#64 check 3
theorem copy29 : Copy 29 0x2172dc#64 0x2172f8#64 0x217368#64 0x30#64 := by
  copyParentAt 29 from 0x30#64 returning 0x2172ec#64 check 3
theorem copy30 : Copy 30 0x2172f8#64 0x217314#64 0x217368#64 0x28#64 := by
  copyParentAt 30 from 0x28#64 returning 0x217308#64 check 3
theorem copy31 : Copy 31 0x217314#64 0x217330#64 0x217368#64 0x20#64 := by
  copyParentAt 31 from 0x20#64 returning 0x217324#64 check 3
theorem copy32 : Copy 32 0x217330#64 0x21734c#64 0x217368#64 0x18#64 := by
  copyParentAt 32 from 0x18#64 returning 0x217340#64 check 3
theorem copy33 : Copy 33 0x21734c#64 0x217374#64 0x217368#64 0x10#64 := by
  copyParentAt 33 from 0x10#64 returning 0x21735c#64 check 3
theorem copy34 : Copy 34 0x217374#64 0x217398#64 0x216d78#64 0x40#64 := by
  copyParentAt 34 from 0x40#64 returning 0x217384#64 check 5

end Path

end Harness.Sha2.Fpk16
