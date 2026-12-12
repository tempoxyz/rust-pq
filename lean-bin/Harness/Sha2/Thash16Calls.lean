import Harness.Sha2.Thash16Code
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Kg16Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem toReserve (s : State) (len : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a174#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x24 : s.readReg64 (.gpr 24#5) = 22#64)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21a18c#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 8#64) →
      t.readReg64 (.gpr 1#5) = 22#64 →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := thash16_hasCode
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem toCopy (s : State) (mp ptr : BitVec 64) (len : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a18c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x22 : s.readReg64 (.gpr 22#5) = mp)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21a12c#64 →
      t.readReg64 (.gpr 0#5) = (ptr + 22#64) →
      t.readReg64 (.gpr 1#5) = mp →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 23#5) = ptr →
      t.readReg64 (.gpr 24#5) = 22#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((s.sp + 24#64) ↦₆₄ 22#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((s.sp + 24#64) ↦₆₄ 22#64) ∗ F) post := by
  have hcode := thash16_hasCode
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem toSha (s : State) (seed ptr : BitVec 64) (len : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a12c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = seed)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x23 : s.readReg64 (.gpr 23#5) = ptr)
    (x24 : s.readReg64 (.gpr 24#5) = 22#64)
    (next : ∀ t : State, t.pc = 0x21a194#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21a148#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 1#5) = (seed + 64#64) →
      t.readReg64 (.gpr 2#5) = 64#64 →
      t.readReg64 (.gpr 3#5) = ptr →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (22+len) →
      KeepRegs [19#5, 20#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (22+len)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 22#64) ∗ F) post := by
  have hcode := thash16_hasCode
  rw [BitVec.ofNat_add] at next
  wp_sym_steps 7
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem toResult (s : State) (out : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a148#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21a158#64 →
      t.readReg64 (.gpr 0#5) = out →
      t.readReg64 (.gpr 1#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 2#5) = 16#64 →
      KeepRegs [27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := thash16_hasCode
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]


end Harness.Sha2.Thash16
