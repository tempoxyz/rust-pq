/-
`hash::start::<16>` in the harness ELF: a fresh sponge absorbs `PK.seed` and the 32-byte
address. The two absorb loops are generated (`Start16Loops.lean`); this file proves the NEON
block between them, which serializes the address, and composes the function.
-/
import Harness.Shake.Start16Loops
import Harness.Shake.Adrs
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs

namespace Harness.Shake.Start16

arm64_proof_prelude

/-! ## Serializing the address (`0x225594` to `0x225694`) -/

set_option maxHeartbeats 80000000 in
/-- The 61 instructions as stepped: eight 32-bit stores, each equal to a byte-swapped field. -/
theorem neon_raw (s : State) (a t lt : BitVec 64) (kp w2 w3 : BitVec 32)
    (u0 u1 u2 u3 pos : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225594#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = a)
    (hnext : ∀ (s' : State) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) (u0' u1' u2' u3' : BitVec 64),
      v0 = be32 (lt.extractLsb' 0 32) → v1 = 0#32 → v2 = (be64 t).extractLsb' 0 32 →
      v3 = (be64 t).extractLsb' 32 32 → v4 = be32 (lt.extractLsb' 32 32) → v5 = be32 kp →
      v6 = be32 w2 → v7 = be32 w3 →
      s'.pc = 0x225694#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = pos → s'.readReg64 (.gpr 20#5) = s.sp + 240#64 →
      s'.readReg64 (.gpr 21#5) = 0#64 → s'.readReg64 (.gpr 22#5) = s.sp + 32#64 →
      K_adrs s s' →
      SepWP Harness.Text.textProg target s'
      ((a ↦₆₄ t) ∗ ((a + 8#64) ↦₆₄ lt) ∗ ((a + 16#64) ↦₃₂ kp) ∗ ((a + 20#64) ↦₃₂ w2) ∗
       ((a + 24#64) ↦₃₂ w3) ∗ Tables ∗
       (s.sp ↦₆₄ u0') ∗ ((s.sp + 8#64) ↦₆₄ u1') ∗ ((s.sp + 16#64) ↦₆₄ u2') ∗
       ((s.sp + 24#64) ↦₆₄ u3') ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦₃₂ v0) ∗ ((s.sp + 244#64) ↦₃₂ v1) ∗ ((s.sp + 248#64) ↦₃₂ v2) ∗
       ((s.sp + 252#64) ↦₃₂ v3) ∗ ((s.sp + 256#64) ↦₃₂ v4) ∗ ((s.sp + 260#64) ↦₃₂ v5) ∗
       ((s.sp + 264#64) ↦₃₂ v6) ∗ ((s.sp + 268#64) ↦₃₂ v7) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((a ↦₆₄ t) ∗ ((a + 8#64) ↦₆₄ lt) ∗ ((a + 16#64) ↦₃₂ kp) ∗ ((a + 20#64) ↦₃₂ w2) ∗
       ((a + 24#64) ↦₃₂ w3) ∗ Tables ∗
       (s.sp ↦₆₄ u0) ∗ ((s.sp + 8#64) ↦₆₄ u1) ∗ ((s.sp + 16#64) ↦₆₄ u2) ∗
       ((s.sp + 24#64) ↦₆₄ u3) ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦₃₂ o0) ∗ ((s.sp + 244#64) ↦₃₂ o1) ∗ ((s.sp + 248#64) ↦₃₂ o2) ∗
       ((s.sp + 252#64) ↦₃₂ o3) ∗ ((s.sp + 256#64) ↦₃₂ o4) ∗ ((s.sp + 260#64) ↦₃₂ o5) ∗
       ((s.sp + 264#64) ↦₃₂ o6) ∗ ((s.sp + 268#64) ↦₃₂ o7) ∗ F) post := by
  have hcode := start16_hasCode
  simp only [Tables]
  wp_sym_steps 61
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · neon_cell
  · neon_cell
  · neon_cell
  · neon_cell
  · neon_cell
  · neon_cell
  · neon_cell
  · neon_cell
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  all_goals try (simp only [wp_norm]; done)
  all_goals k_stepped_adrs

/-- The address block: from a Rust `Adrs` at `x20`, the 32 bytes `Adrs.bytes` at `sp + 240`. -/
theorem neon (s : State) (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (u0 u1 u2 u3 pos : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225594#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = a)
    (hnext : ∀ (s' : State) (u0' u1' u2' u3' : BitVec 64),
      s'.pc = 0x225694#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = pos → s'.readReg64 (.gpr 20#5) = s.sp + 240#64 →
      s'.readReg64 (.gpr 21#5) = 0#64 → s'.readReg64 (.gpr 22#5) = s.sp + 32#64 →
      K_adrs s s' →
      SepWP Harness.Text.textProg target s'
      (At a layer tree typ kp w2 w3 ∗ Tables ∗
       (s.sp ↦₆₄ u0') ∗ ((s.sp + 8#64) ↦₆₄ u1') ∗ ((s.sp + 16#64) ↦₆₄ u2') ∗
       ((s.sp + 24#64) ↦₆₄ u3') ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦ₛ bytesOf layer tree typ kp w2 w3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (At a layer tree typ kp w2 w3 ∗ Tables ∗
       (s.sp ↦₆₄ u0) ∗ ((s.sp + 8#64) ↦₆₄ u1) ∗ ((s.sp + 16#64) ↦₆₄ u2) ∗
       ((s.sp + 24#64) ↦₆₄ u3) ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦₃₂ o0) ∗ ((s.sp + 244#64) ↦₃₂ o1) ∗ ((s.sp + 248#64) ↦₃₂ o2) ∗
       ((s.sp + 252#64) ↦₃₂ o3) ∗ ((s.sp + 256#64) ↦₃₂ o4) ∗ ((s.sp + 260#64) ↦₃₂ o5) ∗
       ((s.sp + 264#64) ↦₃₂ o6) ∗ ((s.sp + 268#64) ↦₃₂ o7) ∗ F) post := by
  refine sepWP_of_pre_eq (by simp only [At, sepConj_assoc]) (neon_raw s a tree (typ ++ layer)
    kp w2 w3 u0 u1 u2 u3 pos o0 o1 o2 o3 o4 o5 o6 o7 F target post hpc hrun hal hx20 ?_)
  intro s' v0 v1 v2 v3 v4 v5 v6 v7 u0' u1' u2' u3' e0 e1 e2 e3 e4 e5 e6 e7 hpc' hrun' hal' hsp'
    hx8' hx20' hx21' hx22' hk'
  subst e0 e1 e2 e3 e4 e5 e6 e7
  rw [lo_append, hi_append]
  have hc := cells_eq s.sp 240 (be32 layer) 0#32 ((be64 tree).extractLsb' 0 32)
    ((be64 tree).extractLsb' 32 32) (be32 typ) (be32 kp) (be32 w2) (be32 w3)
  simp only [Nat.reduceAdd] at hc
  refine sepWP_of_pre_eq ?_ (hnext s' u0' u1' u2' u3' hpc' hrun' hal' hsp' hx8' hx20' hx21' hx22' hk')
  simp only [At, bytesOf]
  rw [← hc]
  simp only [sepConj_assoc]

end Harness.Shake.Start16
