/- The signing entry paths for the six SHA-2 sets. -/
import Harness.Main.SignProcess
import Harness.Main.SignSha2Init
import Harness.Main.VerifySha2_128s
import Harness.Main.VerifySha2_128f
import Harness.Main.VerifySha2_192s
import Harness.Main.VerifySha2_192f
import Harness.Main.VerifySha2_256s
import Harness.Main.VerifySha2_256f

open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup
  KeccakBin.Round Harness.Alloc Harness.Shake Harness.Shake.Sign16

namespace Harness.Main.Sign.Sha2Path

arm64_proof_prelude

abbrev params (f : Form) : _root_.Spec.Params := match f with
  | .s128 => _root_.Spec.sha2_128s
  | .f128 => _root_.Spec.sha2_128f
  | .s192 => _root_.Spec.sha2_192s
  | .f192 => _root_.Spec.sha2_192f
  | .s256 => _root_.Spec.sha2_256s
  | .f256 => _root_.Spec.sha2_256f

abbrev prm (f : Form) : SepProp :=
  Vfy16.PrmR (paramAddr f) (nbytes f) (params f).m (params f).h (params f).d
    (params f).hp (params f).a (params f).k

abbrev padding (f : Form) : Nat := match f with
  | .s128 => 29456
  | .f128 => 29456
  | .s192 => 29568
  | .f192 => 29568
  | .s256 => 25248
  | .f256 => 25248

abbrev depth (f : Form) := 48 + (224 + padding f)

abbrev Args := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
  List (BitVec 8) × List (BitVec 8) × Nat

abbrev constants (f : Form) : SepProp := match f with
  | .s128 | .f128 => Harness.Sha2.Sign16.Constants
  | .s192 | .f192 => Harness.Sha2.Sign24.Constants
  | .s256 | .f256 => Harness.Sha2.Sign32.Constants

abbrev tables (f : Form) : SepProp := prm f ∗ constants f

def coreSpec (f : Form) : Arm64.Spec Args where
  pre := match f with
    | .s128 | .f128 => (Harness.Sha2.Sign16.sign16SpecAt (params f)).pre
    | .s192 | .f192 => (Harness.Sha2.Sign24.sign24SpecAt (params f)).pre
    | .s256 | .f256 => (Harness.Sha2.Sign32.sign32SpecAt (params f)).pre
  post := fun (outp, _, _, msg, sk, rnd, _) s0 _ =>
    OutSig outp s0.sp (_root_.Spec.slhSignInternal (params f) msg sk rnd)

abbrev Core (f : Form) : Prop :=
  subroutine_ok Harness.Text.textProg (coreEntry .sha2 f) (coreSpec f)

theorem internal (f : Form) : Core f := by
  cases f
  · exact Harness.Sha2.Sign16.sign16_ok _root_.Spec.sha2_128s
  · exact Harness.Sha2.Sign16.sign16_ok _root_.Spec.sha2_128f
  · exact Harness.Sha2.Sign24.sign24_ok _root_.Spec.sha2_192s
  · exact Harness.Sha2.Sign24.sign24_ok _root_.Spec.sha2_192f
  · exact Harness.Sha2.Sign32.sign32_ok _root_.Spec.sha2_256s
  · exact Harness.Sha2.Sign32.sign32_ok _root_.Spec.sha2_256f

set_option maxRecDepth 100000 in
theorem init (f : Form) {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ ProcessProof.initial .sha2 f (depth f) (tables f) s0.sp := by
  have h := bss_stack_intro hload hinfo (depth f + 208) (by cases f <;> decide)
  unfold ProcessProof.initial tables
  rw [sepConj_assoc]
  cases f
  · exact ro32_intro hload 0x200190#64 20#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_Sha2_128s_intro hload (sconstants16_intro hload h))
  · exact ro32_intro hload 0x200194#64 0x2c4#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_Sha2_128f_intro hload (sconstants16_intro hload h))
  · exact ro32_intro hload 0x200198#64 0x1a4#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_Sha2_192s_intro hload (sconstants24_intro hload h))
  · exact ro32_intro hload 0x20019c#64 0x204#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_Sha2_192f_intro hload (sconstants24_intro hload h))
  · exact ro32_intro hload 0x2001a0#64 0xe4#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_Sha2_256s_intro hload (sconstants32_intro hload h))
  · exact ro32_intro hload 0x2001a4#64 0x324#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_Sha2_256f_intro hload (sconstants32_intro hload h))

set_option maxHeartbeats 32000000 in
theorem run (f : Form) : ProcessProof.Run .sha2 f (params f) (depth f) (tables f) := by
  intro s msg ctx sk rnd hsk hrnd hctx hm F hpc hrun hal hx0 hx1 hx2 hx3 hx30
  refine context .sha2 f (padding f) (by cases f <;> decide) s msg ctx hctx hm _ _ _ hpc hrun hal hx0 hx1 hx2 hx3 hx30 ?_
  intro s1 pm off Rest hoff pc1 run1 sp1 r0 r1 r2 r3 r30 tr1
  have ha1 : s1.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    simp only [State.spAligned, sp1]
    rwa [BitVec.sub_zero] at h
  have pmpos : 0 < (wcBytes msg ctx).length := by rw [wcBytes_length]; omega
  have hb : off+(wcBytes msg ctx).length+3000000 ≤ 0x1000000 := by
    rw [wcBytes_length]; unfold wcBudget at hoff; omega
  refine call_textProg_frame (internal f)
    (x := (s1.sp, paramAddr f, pm, wcBytes msg ctx, sk, rnd, off))
    (F := Rest ∗ F) pc1 run1 ha1 r30 ?_ ?_ ?_ ?_ ?_
  · intro R h
    cases f <;> (
      simp only [coreSpec, Harness.Sha2.Sign16.sign16SpecAt, Harness.Sha2.Sign24.sign24SpecAt,
        Harness.Sha2.Sign32.sign32SpecAt]
      rw [sepConj_assoc, satisfies_pure_sepConj]
      refine ⟨⟨r0, r1, r2, r3, ⟨rfl, rfl, by constructor <;> decide, by decide, by decide, by decide⟩,
        hsk, hrnd, pmpos, by decide, hb⟩, ?_⟩
      refine Satisfies.mono (Entails.of_eq ?_) h
      simp only [ProcessProof.keyMem, tables, constants, prm, sp1, padding, Nat.reduceAdd, nbytes, rndAddr]
      frame_perm)
  · intro R' sf _ h
    simp only [coreSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [coreSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [coreSpec, satisfies_pure_sepConj] at h
    exact h.1
  intro sf pcf runf spf _ trf
  have haf : sf.spAligned = true := by unfold State.spAligned at *; rwa [spf]
  simp only [coreSpec, OutSig, sepExists_sepConj_left]
  refine SepWP.exists_elim fun cap => SepWP.exists_elim fun ptr =>
    SepWP.exists_elim fun tmp => SepWP.exists_elim fun U => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun ⟨hc, hp, hs, hv⟩ => ?_
  rw [← spf, sepConj_assoc]
  refine SepWP.weaken_pre (sepConj_mono_left (pointsTo64_entails_memRegion _ _)) ?_
  refine sepWP_of_pre_eq ?_ (emit .sha2 f sf cap ptr (ProcessProof.result (params f) msg ctx sk rnd) (U ∗ Rest ∗ F)
    _ _ pcf runf haf hc hp hs hv ?_)
  · unfold ProcessProof.result; ac_rfl
  intro s2 pc2 run2 r0' r8' tr2 Q
  refine SepWP.done pc2 run2 ⟨run2, pc2, r0', r8', ?_⟩
  rw [tr2, trf, tr1]

abbrev Pre := ProcessProof.Pre .sha2
abbrev Post (f : Form) := ProcessProof.Post .sha2 f (params f)

theorem correct (f : Form) : ElfCorrect Harness.elfBytes (Pre f) (Post f) :=
  ProcessProof.correct .sha2 f (params f) (depth f) (tables f) (by cases f <;> decide)
    (init f) (run f)

end Harness.Main.Sign.Sha2Path

namespace Harness.Main

theorem sign_correct_spec_sha2_128s :
    ElfCorrect Harness.elfBytes (Sign.Sha2Path.Pre .s128) (Sign.Sha2Path.Post .s128) :=
  Sign.Sha2Path.correct .s128

theorem sign_correct_spec_sha2_128f :
    ElfCorrect Harness.elfBytes (Sign.Sha2Path.Pre .f128) (Sign.Sha2Path.Post .f128) :=
  Sign.Sha2Path.correct .f128

theorem sign_correct_spec_sha2_192s :
    ElfCorrect Harness.elfBytes (Sign.Sha2Path.Pre .s192) (Sign.Sha2Path.Post .s192) :=
  Sign.Sha2Path.correct .s192

theorem sign_correct_spec_sha2_192f :
    ElfCorrect Harness.elfBytes (Sign.Sha2Path.Pre .f192) (Sign.Sha2Path.Post .f192) :=
  Sign.Sha2Path.correct .f192

theorem sign_correct_spec_sha2_256s :
    ElfCorrect Harness.elfBytes (Sign.Sha2Path.Pre .s256) (Sign.Sha2Path.Post .s256) :=
  Sign.Sha2Path.correct .s256

theorem sign_correct_spec_sha2_256f :
    ElfCorrect Harness.elfBytes (Sign.Sha2Path.Pre .f256) (Sign.Sha2Path.Post .f256) :=
  Sign.Sha2Path.correct .f256

end Harness.Main
