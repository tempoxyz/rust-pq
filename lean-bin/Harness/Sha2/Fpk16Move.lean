import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Math
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SkBlocks16
arm64_proof_prelude

/-- The gather is unrolled. Each entry gives a full small-step proof of
    the call, the comparison and both continuations for this lane. -/
def Pull (s : State) (d : Args) (i : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 544#64) ∧
  s.readReg64 (.gpr 20#5) = (if i = 1 then (s.sp + 570#64) else BitVec.ofNat 64 d.a) ∧
  s.readReg64 (.gpr 21#5) = (s.sp + 3080#64) ∧
  s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k

def Move (i : Nat) (pc cont out slot : BitVec 64) : Prop :=
  ∀ (d : Args) (_ : Good d 16) (_ : i < d.k) (_ : MemcpyOk) (s : State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true → Pull s d i →
    (∀ t : State, t.pc = (if i+1 = d.k then out else cont) → t.status = .Running →
      t.spAligned = true → t.sp = s.sp → Pull t d (i+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ leaf d i) ∗
       ((s.sp + BitVec.ofNat 64 (544+64*i+22)) ↦ₛ leaf d i) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + slot) ↦₆₄ (s.sp + BitVec.ofNat 64 (3064+16*i))) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + BitVec.ofNat 64 (3064+16*i)) 16 ∗
       ((s.sp + BitVec.ofNat 64 (544+64*i+22)) ↦ₛ leaf d i) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + slot) ↦₆₄ (s.sp + BitVec.ofNat 64 (3064+16*i))) ∗ F) post

set_option hygiene false in
macro "gather16_at " i:num " steps " cnt:num " offset " slot:term " retto " pc:term " check " k:num : tactic => `(tactic| (
  intro d g hi hmc s F target post hpc hrun hal r next
  have hcode := fpk16_hasCode
  have hk := g.km
  obtain ⟨x19, x20, x21, x26, x28, x29⟩ := r
  simp at x20
  wp_sym_steps $cnt
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy16 hmc _ (s.sp + BitVec.ofNat 64 (3064+16*$i)) (s.sp + BitVec.ofNat 64 (544+64*$i+22)) (leaf d $i) (leaf_length _ _)
     (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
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
  have u19 : u.readReg64 (.gpr 19#5) = (s.sp + 544#64) := by simp [wp_norm,cu.1,x19]
  have u20 : u.readReg64 (.gpr 20#5) = (if $i = 1 then (s.sp + 570#64) else BitVec.ofNat 64 d.a) := by simp [wp_norm,cu.2.1,x20]
  have u21 : u.readReg64 (.gpr 21#5) = (s.sp + 3080#64) := by simp [wp_norm,cu.2.2.1,x21]
  have u26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a := by simp [wp_norm,cu.2.2.2.2.2.2.2.1,x26]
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
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,uS,u19,u20,u21,u26,u28,u29]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2))

theorem mv1 : Move 1 0x2177e8#64 0x217804#64 0x216b64#64 336#64 := by gather16_at 1 steps 4 offset 336#64 retto 0x2177f8#64 check 3
theorem mv2 : Move 2 0x217804#64 0x217820#64 0x216b64#64 320#64 := by gather16_at 2 steps 5 offset 320#64 retto 0x217818#64 check 2
theorem mv3 : Move 3 0x217820#64 0x217838#64 0x216b64#64 280#64 := by gather16_at 3 steps 4 offset 280#64 retto 0x217830#64 check 2
theorem mv4 : Move 4 0x217838#64 0x217854#64 0x216b64#64 256#64 := by gather16_at 4 steps 5 offset 256#64 retto 0x21784c#64 check 2
theorem mv5 : Move 5 0x217854#64 0x21786c#64 0x216b64#64 248#64 := by gather16_at 5 steps 4 offset 248#64 retto 0x217864#64 check 2
theorem mv6 : Move 6 0x21786c#64 0x217888#64 0x216b64#64 240#64 := by gather16_at 6 steps 5 offset 240#64 retto 0x217880#64 check 2
theorem mv7 : Move 7 0x217888#64 0x2178a0#64 0x216b64#64 232#64 := by gather16_at 7 steps 4 offset 232#64 retto 0x217898#64 check 2
theorem mv8 : Move 8 0x2178a0#64 0x2178bc#64 0x216b64#64 224#64 := by gather16_at 8 steps 5 offset 224#64 retto 0x2178b4#64 check 2
theorem mv9 : Move 9 0x2178bc#64 0x2178d4#64 0x216b64#64 216#64 := by gather16_at 9 steps 4 offset 216#64 retto 0x2178cc#64 check 2
theorem mv10 : Move 10 0x2178d4#64 0x2178f0#64 0x217bb4#64 208#64 := by gather16_at 10 steps 5 offset 208#64 retto 0x2178e8#64 check 2
theorem mv11 : Move 11 0x2178f0#64 0x21790c#64 0x217bb4#64 200#64 := by gather16_at 11 steps 4 offset 200#64 retto 0x217900#64 check 3
theorem mv12 : Move 12 0x21790c#64 0x21792c#64 0x217bb4#64 192#64 := by gather16_at 12 steps 5 offset 192#64 retto 0x217920#64 check 3
theorem mv13 : Move 13 0x21792c#64 0x217948#64 0x217bb4#64 184#64 := by gather16_at 13 steps 4 offset 184#64 retto 0x21793c#64 check 3
theorem mv14 : Move 14 0x217948#64 0x217968#64 0x217bb4#64 176#64 := by gather16_at 14 steps 5 offset 176#64 retto 0x21795c#64 check 3
theorem mv15 : Move 15 0x217968#64 0x217984#64 0x217bb4#64 168#64 := by gather16_at 15 steps 4 offset 168#64 retto 0x217978#64 check 3
theorem mv16 : Move 16 0x217984#64 0x2179a4#64 0x217bb4#64 160#64 := by gather16_at 16 steps 5 offset 160#64 retto 0x217998#64 check 3
theorem mv17 : Move 17 0x2179a4#64 0x2179c0#64 0x217bb4#64 152#64 := by gather16_at 17 steps 4 offset 152#64 retto 0x2179b4#64 check 3
theorem mv18 : Move 18 0x2179c0#64 0x2179e0#64 0x217bb4#64 144#64 := by gather16_at 18 steps 5 offset 144#64 retto 0x2179d4#64 check 3
theorem mv19 : Move 19 0x2179e0#64 0x2179fc#64 0x217bb4#64 136#64 := by gather16_at 19 steps 4 offset 136#64 retto 0x2179f0#64 check 3
theorem mv20 : Move 20 0x2179fc#64 0x217a1c#64 0x217bb4#64 128#64 := by gather16_at 20 steps 5 offset 128#64 retto 0x217a10#64 check 3
theorem mv21 : Move 21 0x217a1c#64 0x217a38#64 0x217bb4#64 120#64 := by gather16_at 21 steps 4 offset 120#64 retto 0x217a2c#64 check 3
theorem mv22 : Move 22 0x217a38#64 0x217a58#64 0x217bb4#64 112#64 := by gather16_at 22 steps 5 offset 112#64 retto 0x217a4c#64 check 3
theorem mv23 : Move 23 0x217a58#64 0x217a74#64 0x217bb4#64 104#64 := by gather16_at 23 steps 4 offset 104#64 retto 0x217a68#64 check 3
theorem mv24 : Move 24 0x217a74#64 0x217a94#64 0x217bb4#64 96#64 := by gather16_at 24 steps 5 offset 96#64 retto 0x217a88#64 check 3
theorem mv25 : Move 25 0x217a94#64 0x217ab0#64 0x217bb4#64 88#64 := by gather16_at 25 steps 4 offset 88#64 retto 0x217aa4#64 check 3
theorem mv26 : Move 26 0x217ab0#64 0x217ad0#64 0x217bb4#64 80#64 := by gather16_at 26 steps 5 offset 80#64 retto 0x217ac4#64 check 3
theorem mv27 : Move 27 0x217ad0#64 0x217aec#64 0x217bb4#64 72#64 := by gather16_at 27 steps 4 offset 72#64 retto 0x217ae0#64 check 3
theorem mv28 : Move 28 0x217aec#64 0x217b0c#64 0x217bb4#64 56#64 := by gather16_at 28 steps 5 offset 56#64 retto 0x217b00#64 check 3
theorem mv29 : Move 29 0x217b0c#64 0x217b28#64 0x217bb4#64 48#64 := by gather16_at 29 steps 4 offset 48#64 retto 0x217b1c#64 check 3
theorem mv30 : Move 30 0x217b28#64 0x217b48#64 0x217bb4#64 40#64 := by gather16_at 30 steps 5 offset 40#64 retto 0x217b3c#64 check 3
theorem mv31 : Move 31 0x217b48#64 0x217b64#64 0x217bb4#64 32#64 := by gather16_at 31 steps 4 offset 32#64 retto 0x217b58#64 check 3
theorem mv32 : Move 32 0x217b64#64 0x217b84#64 0x217bb4#64 24#64 := by gather16_at 32 steps 5 offset 24#64 retto 0x217b78#64 check 3
theorem mv33 : Move 33 0x217b84#64 0x217ba0#64 0x217bb4#64 16#64 := by gather16_at 33 steps 4 offset 16#64 retto 0x217b94#64 check 3
theorem mv34 : Move 34 0x217ba0#64 0x217bb4#64 0x217bb4#64 64#64 := by gather16_at 34 steps 5 offset 64#64 retto 0x217bb4#64 check 0

end Harness.Sha2.Fpk16
