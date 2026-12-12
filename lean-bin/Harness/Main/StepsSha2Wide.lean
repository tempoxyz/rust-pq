/- SHA2-192/256: dispatch the four sets and obtain all read-only tables from the same loaded process. -/
import Harness.Main.CodeSha2Wide
import Harness.Main.StepsSha2_16
import Harness.Sha2.Kg24Specs
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup Harness.MemOps

namespace Harness.Main

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (74 bytes read, op 0 = keygen, set 2) to the `bl` of the
SHA2-192s keygen wrapper at `0x2328e8`. -/
theorem dispatchS2_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 74#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2328e8#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x2134f8#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 2#8) ∗ (0x200198#64 ↦₃₂ᵣ 0x1a4#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 2#8) ∗ (0x200198#64 ↦₃₂ᵣ 0x1a4#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS2_hasCode
  have hk := kgcallS2_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (74 bytes read, op 0 = keygen, set 3) to the `bl` of the
SHA2-192f keygen wrapper at `0x232848`. -/
theorem dispatchS3_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 74#64)
    (hnext : ∀ s1 : State, s1.pc = 0x232848#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x213554#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 3#8) ∗ (0x20019c#64 ↦₃₂ᵣ 0x204#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 3#8) ∗ (0x20019c#64 ↦₃₂ᵣ 0x204#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS3_hasCode
  have hk := kgcallS3_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (98 bytes read, op 0 = keygen, set 4) to the `bl` of the
SHA2-256s keygen wrapper at `0x2329bc`. -/
theorem dispatchS4_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 98#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2329bc#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x213440#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 4#8) ∗ (0x2001a0#64 ↦₃₂ᵣ 0xe4#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 4#8) ∗ (0x2001a0#64 ↦₃₂ᵣ 0xe4#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS4_hasCode
  have hk := kgcallS4_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (98 bytes read, op 0 = keygen, set 5) to the `bl` of the
SHA2-256f keygen wrapper at `0x2328fc`. -/
theorem dispatchS5_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 98#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2328fc#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x213668#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 5#8) ∗ (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 5#8) ∗ (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS5_hasCode
  have hk := kgcallS5_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

abbrev ROSetSW (ja : BitVec 64) (jv : BitVec 32) : SepProp :=
  (ja ↦₃₂ᵣ jv) ∗ Harness.Sha2.Kg24.RoX ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0)

set_option maxRecDepth 100000 in
theorem roSetSW_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (ja : BitVec 64) (jv : BitVec 32)
    (hlo : 0x200000 ≤ ja.toNat) (hhi : ja.toNat + 4 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (ja.toNat - 0x200000)).take 4 = unpack32 jv)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ ROSetSW ja jv ∗ P := by
  simp only [ROSetSW, Harness.Sha2.Kg24.RoX, Harness.Sha2.Kg24.RoW, Harness.Sha2.SF256.KTab,
    Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2, Harness.Sha2.Kg24.Zeros,
    Harness.Sha2.Kg24.Fifteens, Harness.Sha2.Kg24.Ones, sepConj_assoc]
  rw [ro32Array_eq,pointsToWords64RO_eq_pointsToBytesRO,pointsToWords64RO_eq_pointsToBytesRO]
  refine ro32_intro hload _ _ hlo hhi hbs ?_
  iterate 2 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 4 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

/-- The loaded state holds the SHA2 read-only constants, `K` bytes of stack scratch and the
zeroed input buffer. -/
theorem init_memSW {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0)
    (ja : BitVec 64) (jv : BitVec 32)
    (hlo : 0x200000 ≤ ja.toNat) (hhi : ja.toNat + 4 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (ja.toNat - 0x200000)).take 4 = unpack32 jv)
    (K : Nat) (hK : K ≤ 262144) :
    s0.mem ⊨ ROSetSW ja jv ∗ (memRegion (s0.sp - BitVec.ofNat 64 K) K ∗
      (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)) := by
  apply roSetSW_intro hload ja jv hlo hhi hbs
  have hst := hinfo.scratch_supportedOn (K := K) (Nat.le_trans hK (Nat.le_max_left _ _))
  simp only at hst
  rw [← hinfo.s0_sp] at hst
  have hbss := holds_bss hload 0x1000640 0x100000 (by decide)
  rw [show 0x244000#64 + BitVec.ofNat 64 0x1000640 = 0x1244640#64 from rfl] at hbss
  have h1 : (0x1244640#64).toNat = 0x1244640 := rfl
  have h2 : (List.replicate 0x100000 (0#8)).length = 0x100000 := List.length_replicate
  have hbs := SupportedOn.of_holdsBytes_rw0 (by rw [h1, h2]; decide) hbss
  rw [h1, h2] at hbs
  have hfloor := hinfo.stackBase_floor
  have hhead := hinfo.sp0_headroom.2
  rw [← hinfo.s0_sp] at hhead
  unfold STACK_BASE_MIN at hfloor
  have hsp := s0.sp.isLt
  exact (SupportedOn.sepConj_interval (lo := 0) (hi := 2 ^ 64) hst hbs
    (Or.inr (by omega)) ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.le_of_lt hsp, by decide⟩).satisfies

end Harness.Main
