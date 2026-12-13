import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Math
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks24Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks24
arm64_proof_prelude

def Writing (s : State) (d : Args) (i : Nat) (z : Block) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (24*i) ∧
  s.readReg64 (.gpr 20#5) = (s.sp + 2760#64 + BitVec.ofNat 64 (24*i)) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d.k-i) ∧
  s.readReg64 (.gpr 22#5) = d.ctx ∧
  s.readReg64 (.gpr 23#5) = d.out ∧
  s.readReg64 (.gpr 21#5) = z.ptr

def Moving (s : State) (d : Args) (i : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (24*i) ∧
  s.readReg64 (.gpr 20#5) = (s.sp + 2760#64 + BitVec.ofNat 64 (24*i)) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d.k-i) ∧
  s.readReg64 (.gpr 22#5) = d.ctx ∧
  s.readReg64 (.gpr 23#5) = d.out

def Packed (sp : BitVec 64) (d : Args) (start i : Nat) (z : Block) : SepProp :=
  live (sp + 3600#64) start (24*i) z (roots d i) ∗
  ((sp + 3616#64) ↦₆₄ BitVec.ofNat 64 (24*i)) ∗ stackFrameAt sp 112

theorem roots_next (d : Args) (i : Nat) : roots d (i+1) = roots d i ++ node d i := by
  simp [roots,List.range_succ]

theorem root_slice (d : Args) (k i : Nat) (hi : i < k) :
    ProofLib.ByteSlice.slice (roots d k) (24*i) 24 = node d i := by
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
      (ptr ↦ₛ roots d i) ∗ ((ptr + BitVec.ofNat 64 (24*i)) ↦ₛ node d i) := by
  rw [roots_next,pointsToBytes_append,roots_len]

set_option maxHeartbeats 16000000 in
theorem capacity (s : State) (d : Args) (start i : Nat) (z : Block)
    (g : Good d 24) (hi : i < d.k) (ok : RootVec.Ok start 24 (24*i) z)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e108#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = (if z.cap < 24*i+24 then 0x21e140#64 else 0x21e118#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Writing t d i z → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 3600#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 3600#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x28, x22, x23, x21⟩ := r
  have hk := g.km
  have hl := ok.cap
  have hr := ok.room
  have room : (BitVec.ofNat 64 z.cap - BitVec.ofNat 64 (24*i)).ule 23#64 =
      decide (z.cap < 24*i+24) := by
    simp only [BitVec.ule,BitVec.toNat_sub,BitVec.toNat_ofNat,decide_eq_decide]
    omega
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem growArgs (s : State) (d : Args) (i : Nat) (z : Block) (P : SepProp)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e140#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21e158#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 3600#64) →
      t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (24*i) →
      t.readReg64 (.gpr 2#5) = 24#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      Moving t d i → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (P ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (P ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x28, x22, x23, x21⟩ := r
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
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem reloaded (s : State) (d : Args) (i : Nat) (z : Block)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e158#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Moving s d i)
    (next : ∀ t : State, t.pc = 0x21e118#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Writing t d i z → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 3600#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 3616#64) ↦₆₄ BitVec.ofNat 64 (24*i)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 3600#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 3616#64) ↦₆₄ BitVec.ofNat 64 (24*i)) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x28, x22, x23⟩ := r
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.Fpk24
