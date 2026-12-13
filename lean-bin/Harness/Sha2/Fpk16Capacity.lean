import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Math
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

def Writing (s : State) (d : Args) (i : Nat) (z : Block) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (16*i) ∧
  s.readReg64 (.gpr 20#5) = (s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d.k-i) ∧
  s.readReg64 (.gpr 21#5) = z.ptr

def Moving (s : State) (d : Args) (i : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (16*i) ∧
  s.readReg64 (.gpr 20#5) = (s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d.k-i)

def Packed (sp : BitVec 64) (d : Args) (start i : Nat) (z : Block) : SepProp :=
  live (sp + 3624#64) start (16*i) z (roots d i) ∗
  ((sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*i)) ∗ stackFrameAt sp 112

theorem roots_next (d : Args) (i : Nat) : roots d (i+1) = roots d i ++ node d i := by
  simp [roots,List.range_succ]

theorem root_slice (d : Args) (k i : Nat) (hi : i < k) :
    ProofLib.ByteSlice.slice (roots d k) (16*i) 16 = node d i := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [roots_next,ProofLib.ByteSlice.slice]
    by_cases hm : i = m
    · subst m
      rw [← roots_len d i,List.drop_left,
          List.take_of_length_le (by rw [node_length];omega)]
    · rw [List.drop_append_of_le_length (by rw [roots_len];omega),
        List.take_append_of_le_length (by rw [List.length_drop,roots_len];omega)]
      exact ih (by omega)

theorem storeRoot (ptr : BitVec 64) (d : Args) (i : Nat) :
    (ptr ↦ₛ roots d (i+1)) =
      (ptr ↦ₛ roots d i) ∗ ((ptr + BitVec.ofNat 64 (16*i)) ↦ₛ node d i) := by
  rw [roots_next,pointsToBytes_append,roots_len]

set_option maxHeartbeats 16000000 in
theorem capacity (s : State) (d : Args) (start i : Nat) (z : Block)
    (g : Good d 16) (hi : i < d.k) (ok : RootVec.Ok start 16 (16*i) z)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = (if z.cap < 16*i+16 then 0x216bc4#64 else 0x216b9c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Writing t d i z → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 3624#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 3624#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨x19, x20, x28, x21⟩ := r
  have hk := g.km
  have hl := ok.cap
  have hr := ok.room
  have room : (BitVec.ofNat 64 z.cap - BitVec.ofNat 64 (16*i)).ule 15#64 =
      decide (z.cap < 16*i+16) := by
    simp only [BitVec.ule,BitVec.toNat_sub,BitVec.toNat_ofNat,decide_eq_decide]
    omega
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem growArgs (s : State) (d : Args) (i : Nat) (z : Block) (P : SepProp)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216bc4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x216bdc#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 3624#64) →
      t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (16*i) →
      t.readReg64 (.gpr 2#5) = 16#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      Moving t d i → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (P ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (P ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨x19, x20, x28, x21⟩ := r
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem reloaded (s : State) (d : Args) (i : Nat) (z : Block)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216bdc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Moving s d i)
    (next : ∀ t : State, t.pc = 0x216b9c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Writing t d i z → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 3624#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*i)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 3624#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*i)) ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨x19, x20, x28⟩ := r
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.Fpk16
