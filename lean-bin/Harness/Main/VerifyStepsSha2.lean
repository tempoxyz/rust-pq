/- Checked dispatch, call and result blocks of the six SHA2 verification paths. -/
import Harness.Main.VerifyStepsAll
import Harness.Main.CodeSha2
import Harness.Main.CodeSha2Wide
open Arm64 ProofLib ProofLib.ProgramReflection ProofLib.GenDecodes KeccakBin.Round

namespace Harness.Main

gen_concrete_fetches hmainVS Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0xa4c, 0xa88), (0x11cc, 0x11e4), (0xc7c, 0xcb8), (0x12a4, 0x12c0), (0xb8c, 0xbc8), (0x1244, 0x1260), (0xbdc, 0xc18), (0x1264, 0x1280), (0xaec, 0xb28), (0x1208, 0x1224), (0xccc, 0xd08), (0x12c4, 0x12e0)]

def vchkS0Words : List (BitVec 32) := [0x7100091f#32, 0x540023e1#32, 0xf100853f#32, 0x540029a9#32, 0x9283da28#32, 0x9283d5ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002f02#32, 0xb40034e8#32, 0xf0008188#32, 0x9283da4a#32, 0x39544905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54003a22#32]

theorem vchkS0_hasCode : Harness.Text.mainProg.hasCode 0x21382c#64 vchkS0Words :=
  Harness.Text.mainProg_hasWords 659 16 _ rfl (by decide +kernel)

def vcallS0Words : List (BitVec 32) := [0xf0008184#32, 0x91144c84#32, 0xd503201f#32, 0x10f63440#32, 0x8b050081#32, 0x5283d603#32, 0x14000036#32]

theorem vcallS0_hasCode : Harness.Text.mainProg.hasCode 0x213fac#64 vcallS0Words :=
  Harness.Text.mainProg_hasWords 1139 7 _ rfl (by decide +kernel)

def vchkS1Words : List (BitVec 32) := [0x7100091f#32, 0x540015e1#32, 0xf100853f#32, 0x54001ba9#32, 0x92885c28#32, 0x928857ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002102#32, 0xb40026e8#32, 0xb00081a8#32, 0x92885c4a#32, 0x39648905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54002f62#32]

theorem vchkS1_hasCode : Harness.Text.mainProg.hasCode 0x213a5c#64 vchkS1Words :=
  Harness.Text.mainProg_hasWords 799 16 _ rfl (by decide +kernel)

def vcallS1Words : List (BitVec 32) := [0x900081a4#32, 0x91248c84#32, 0xd503201f#32, 0x10f62c40#32, 0x8b050081#32, 0x52885803#32, 0x94007d21#32, 0x14000020#32]

theorem vcallS1_hasCode : Harness.Text.mainProg.hasCode 0x214084#64 vcallS1Words :=
  Harness.Text.mainProg_hasWords 1193 8 _ rfl (by decide +kernel)

def vchkS2Words : List (BitVec 32) := [0x7100091f#32, 0x54001be1#32, 0xf100c53f#32, 0x540021a9#32, 0x9287f228#32, 0x9287ebea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002702#32, 0xb4002ce8#32, 0xb00081a8#32, 0x9287f24a#32, 0x39574905#32, 0x8b0a0128#32, 0xeb050102#32, 0x540033e2#32]

theorem vchkS2_hasCode : Harness.Text.mainProg.hasCode 0x21396c#64 vchkS2Words :=
  Harness.Text.mainProg_hasWords 739 16 _ rfl (by decide +kernel)

def vcallS2Words : List (BitVec 32) := [0x900081a4#32, 0x91174c84#32, 0xd503201f#32, 0x10f63300#32, 0x8b050081#32, 0x5287ec03#32, 0x94007e18#32, 0x14000038#32]

theorem vcallS2_hasCode : Harness.Text.mainProg.hasCode 0x214024#64 vcallS2Words :=
  Harness.Text.mainProg_hasWords 1169 8 _ rfl (by decide +kernel)

def vchkS3Words : List (BitVec 32) := [0x7100091f#32, 0x540019e1#32, 0xf100c53f#32, 0x54001fa9#32, 0x92917028#32, 0x929169ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002502#32, 0xb4002ae8#32, 0xd00081c8#32, 0x9291704a#32, 0x39470905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54003262#32]

theorem vchkS3_hasCode : Harness.Text.mainProg.hasCode 0x2139bc#64 vchkS3Words :=
  Harness.Text.mainProg_hasWords 759 16 _ rfl (by decide +kernel)

def vcallS3Words : List (BitVec 32) := [0xb00081c4#32, 0x91070c84#32, 0xd503201f#32, 0x10f630c0#32, 0x8b050081#32, 0x52916a03#32, 0x94007e10#32, 0x14000030#32]

theorem vcallS3_hasCode : Harness.Text.mainProg.hasCode 0x214044#64 vcallS3Words :=
  Harness.Text.mainProg_hasWords 1177 8 _ rfl (by decide +kernel)

def vchkS4Words : List (BitVec 32) := [0x7100091f#32, 0x54001fe1#32, 0xf101053f#32, 0x540025a9#32, 0x928e9428#32, 0x928e8bea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54002b02#32, 0xb40030e8#32, 0x900081c8#32, 0x928e944a#32, 0x396b8905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54003702#32]

theorem vchkS4_hasCode : Harness.Text.mainProg.hasCode 0x2138cc#64 vchkS4Words :=
  Harness.Text.mainProg_hasWords 699 16 _ rfl (by decide +kernel)

def vcallS4Words : List (BitVec 32) := [0x900081c4#32, 0x912b8c84#32, 0xd503201f#32, 0x10f63760#32, 0x8b050081#32, 0x528e8c03#32, 0x94007f1a#32, 0x14000047#32]

theorem vcallS4_hasCode : Harness.Text.mainProg.hasCode 0x213fe8#64 vcallS4Words :=
  Harness.Text.mainProg_hasWords 1154 8 _ rfl (by decide +kernel)

def vchkS5Words : List (BitVec 32) := [0x7100091f#32, 0x540013e1#32, 0xf101053f#32, 0x540019a9#32, 0x92986028#32, 0x929857ea#32, 0x8b080128#32, 0xeb0a011f#32, 0x54001f02#32, 0xb40024e8#32, 0xb00081e8#32, 0x9298604a#32, 0x39650905#32, 0x8b0a0128#32, 0xeb050102#32, 0x54002de2#32]

theorem vchkS5_hasCode : Harness.Text.mainProg.hasCode 0x213aac#64 vchkS5Words :=
  Harness.Text.mainProg_hasWords 819 16 _ rfl (by decide +kernel)

def vcallS5Words : List (BitVec 32) := [0x900081e4#32, 0x91250c84#32, 0xd503201f#32, 0x10f63040#32, 0x8b050081#32, 0x52985803#32, 0x94007eeb#32, 0x14000018#32]

theorem vcallS5_hasCode : Harness.Text.mainProg.hasCode 0x2140a4#64 vcallS5Words :=
  Harness.Text.mainProg_hasWords 1201 8 _ rfl (by decide +kernel)

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- Set 0's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdispS0_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 7891 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x233520#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200640#64 →
      s1.readReg64 (.gpr 1#5) = 0x1246513#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 7891#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 7856#64 → s1.readReg64 (.gpr 4#5) = 0x1246513#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x2140a0#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 0#8) ∗ (0x200190#64 ↦₃₂ᵣ 0x14#32) ∗
          (0x1246512#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 0#8) ∗ (0x200190#64 ↦₃₂ᵣ 0x14#32) ∗
        (0x1246512#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS0_hasCode
  have hk := kgcallS0_hasCode
  have hv := vchkS0_hasCode
  have hc := vcallS0_hasCode
  have hc' := vcallS1_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 33#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709543760#64).ule (L - 7890#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 7890#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 7891#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  wp_sym_step
  wp_sym_steps 1
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 1's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdispS1_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 17123 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x233520#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200618#64 →
      s1.readReg64 (.gpr 1#5) = 0x1248923#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 17123#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 17088#64 → s1.readReg64 (.gpr 4#5) = 0x1248923#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x2140a0#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 1#8) ∗ (0x200194#64 ↦₃₂ᵣ 0x2c4#32) ∗
          (0x1248922#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 1#8) ∗ (0x200194#64 ↦₃₂ᵣ 0x2c4#32) ∗
        (0x1248922#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS1_hasCode
  have hk := kgcallS1_hasCode
  have hv := vchkS1_hasCode
  have hc := vcallS1_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 33#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709534528#64).ule (L - 17122#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 17122#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 17123#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 2's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdispS2_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 16275 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x23389c#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200690#64 →
      s1.readReg64 (.gpr 1#5) = 0x12485d3#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 16275#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 16224#64 → s1.readReg64 (.gpr 4#5) = 0x12485d3#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x214040#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 2#8) ∗ (0x200198#64 ↦₃₂ᵣ 0x1a4#32) ∗
          (0x12485d2#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 2#8) ∗ (0x200198#64 ↦₃₂ᵣ 0x1a4#32) ∗
        (0x12485d2#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS2_hasCode
  have hk := kgcallS2_hasCode
  have hv := vchkS2_hasCode
  have hc := vcallS2_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 49#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709535392#64).ule (L - 16274#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 16274#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 16275#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 3's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdispS3_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 35715 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x23389c#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x200668#64 →
      s1.readReg64 (.gpr 1#5) = 0x124d1c3#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 35715#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 35664#64 → s1.readReg64 (.gpr 4#5) = 0x124d1c3#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x214060#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 3#8) ∗ (0x20019c#64 ↦₃₂ᵣ 0x204#32) ∗
          (0x124d1c2#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 3#8) ∗ (0x20019c#64 ↦₃₂ᵣ 0x204#32) ∗
        (0x124d1c2#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS3_hasCode
  have hk := kgcallS3_hasCode
  have hv := vchkS3_hasCode
  have hc := vcallS3_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 49#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709515952#64).ule (L - 35714#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 35714#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 35715#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 4's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdispS4_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 29859 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x233c68#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x2006e0#64 →
      s1.readReg64 (.gpr 1#5) = 0x124bae3#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 29859#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 29792#64 → s1.readReg64 (.gpr 4#5) = 0x124bae3#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x214004#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 4#8) ∗ (0x2001a0#64 ↦₃₂ᵣ 0xe4#32) ∗
          (0x124bae2#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 4#8) ∗ (0x2001a0#64 ↦₃₂ᵣ 0xe4#32) ∗
        (0x124bae2#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS4_hasCode
  have hk := kgcallS4_hasCode
  have hv := vchkS4_hasCode
  have hc := vcallS4_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 65#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709521824#64).ule (L - 29858#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 29858#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 29859#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- Set 5's verify dispatch: from the length dispatch at `0x212e48` to the call of the verifier. -/
theorem vdispS5_wp (s : State) (cl : BitVec 8) (L : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L)
    (hL1 : 49923 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = 0x233c68#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = 0x2006b8#64 →
      s1.readReg64 (.gpr 1#5) = 0x1250943#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 49923#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = 49856#64 → s1.readReg64 (.gpr 4#5) = 0x1250943#64 →
      s1.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = 0x2140c0#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 5#8) ∗ (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗
          (0x1250942#64 ↦₈ cl) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 5#8) ∗ (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗
        (0x1250942#64 ↦₈ cl) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS5_hasCode
  have hk := kgcallS5_hasCode
  have hv := vchkS5_hasCode
  have hc := vcallS5_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 65#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709501760#64).ule (L - 49922#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 49922#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 49923#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  wp_sym_steps 3
  wp_sym_steps 9
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 40
  wp_sym_step
  wp_sym_steps 6
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
theorem voutS1_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2140a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcallS1_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
theorem voutS2_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214040#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcallS2_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
theorem voutS3_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214060#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcallS3_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
theorem voutS4_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214004#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcallS4_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
theorem voutS5_wp (s : State) (r : BitVec 64)
    (hva : s.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2140c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = r)
    (hnext : ∀ s1 : State, s1.pc = 0x214138#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout [BitVec.zeroExtend 8 r] →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x214138#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x214130#64) ∗ (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x214138#64 s
      (memRegion (s.sp - 16#64) 8 ∗ memRegion s.sp 1 ∗ F) post := by
  have hcode := vcallS5_hasCode
  have hout := vout_hasCode
  rw [memRegion_one_eq']
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b => ?_
  rw [sepConj_left_comm]
  wp_sym_step
  wp_sym_steps 4
  rw [sepConj_left_comm, show (s.sp ↦₈ BitVec.zeroExtend 8 r) = (s.sp ↦ₛ [BitVec.zeroExtend 8 r]) by
    rw [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]]
  refine wall1_wp _ s.sp _ rfl (by simpa using hva) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm, h3]
  · simp [wp_norm, arm64_norm, h4]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

end Harness.Main
