/-
Composition at all SHAKE signing call sites. Sign.lean discharges each
internal call with a proof over the same pinned executable.
-/
import Harness.Main.SignProcess
import Harness.Main.Verify128s
import Harness.Main.Verify128f
import Harness.Main.Verify192s
import Harness.Main.Verify192f
import Harness.Main.Verify256s
import Harness.Main.Verify256f
import Harness.Shake.Sign16Contract
import Harness.Shake.Sign24Contract
import Harness.Shake.Sign32Contract

open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup
  KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.Alloc Harness.Shake
  Harness.Shake.Sign16

namespace Harness.Main.Sign

arm64_proof_prelude

abbrev params (f : Form) : _root_.Spec.Params := match f with
  | .s128 => _root_.Spec.shake_128s
  | .f128 => _root_.Spec.shake_128f
  | .s192 => _root_.Spec.shake_192s
  | .f192 => _root_.Spec.shake_192f
  | .s256 => _root_.Spec.shake_256s
  | .f256 => _root_.Spec.shake_256f

abbrev prm (f : Form) : SepProp :=
  Vfy16.PrmR (paramAddr f) (nbytes f) (params f).m (params f).h (params f).d
    (params f).hp (params f).a (params f).k

abbrev padding (f : Form) : Nat := match f with
  | .s128 => 10496
  | .f128 => 10496
  | .s192 => 10704
  | .f192 => 10704
  | .s256 => 10784
  | .f256 => 10784

abbrev depth (f : Form) := 48 + (224 + padding f)

abbrev Args := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
  List (BitVec 8) × List (BitVec 8) × Nat

/-- The public wrapper's tail call has the same output ABI for every parameter set. -/
def coreSpec (f : Form) : Arm64.Spec Args where
  pre := match f with
    | .s128 | .f128 => (Sign16.sign16SpecAt (params f)).pre
    | .s192 | .f192 => (Sign24.sign24SpecAt (params f)).pre
    | .s256 | .f256 => (Sign32.sign32SpecAt (params f)).pre
  post := fun (outp, _, _, msg, sk, rnd, _) s0 _ =>
    OutSig outp s0.sp (_root_.Spec.slhSignInternal (params f) msg sk rnd)

abbrev Core (f : Form) : Prop :=
  subroutine_ok Harness.Text.textProg (coreEntry .shake f) (coreSpec f)

/-- SHAKE-128 uses the second constants block. The other signers frame it out. -/
abbrev spareTables (f : Form) : SepProp := match f with
  | .s128 | .f128 => emp
  | _ => Thash16.Tables2

abbrev keyMem (f : Form) (sk rnd : List (BitVec 8)) : SepProp :=
  prm f ∗ (0x1244642#64 ↦ₛ sk) ∗ (rndAddr f ↦ₛ rnd) ∗
    Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ TypS ∗ rc

abbrev result (f : Form) (msg ctx sk rnd : List (BitVec 8)) :=
  _root_.Spec.slhSignInternal (params f) (wcBytes msg ctx) sk rnd

abbrev finalPost (s : State) (sig : List (BitVec 8)) (sf : State) (_ : SepProp) : Prop :=
  sf.status = .Running ∧ sf.pc = 0x213318#64 ∧
  sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
  sf.trace = s.trace ++ TraceEvent.ofBytes .stdout sig

theorem valid (f : Form) : (params f).Valid := by
  cases f
  · exact Vfy16.shake_128s_valid
  · exact Vfy16.shake_128f_valid
  · exact Vfy24.shake_192s_valid
  · exact Vfy24.shake_192f_valid
  · exact Vfy32.shake_256s_valid
  · exact Vfy32.shake_256f_valid

def Enough (f : Form) (off : Nat) : Prop :=
  let p := params f
  match f with
  | .s128 | .f128 =>
      off + p.m + 48 * p.k + 200 + 7 * (p.k * (16 + 16 * p.a)) + p.d * sgW p +
        p.d * (560 + 16 * p.hp) ≤ 0x1000000
  | .s192 | .f192 => Sign24.Limits p (off + p.m)
  | .s256 | .f256 => Sign32.Limits p (off + p.m)

theorem budget (f : Form) (off : Nat) (hoff : off ≤ 0x200000) : Enough f off := by
  have h : Enough f 0x200000 := by
    cases f <;> simp only [Enough, Sign24.Limits, Sign32.Limits] <;> decide
  cases f <;> simp only [Enough, Sign24.Limits, Sign32.Limits] at h ⊢ <;> omega

set_option maxHeartbeats 16000000 in
theorem run (f : Form) (core : Core f) (s : State) (msg ctx sk rnd : List (BitVec 8))
    (hsk : sk.length = 4 * nbytes f) (hrnd : rnd.length = nbytes f)
    (hctx : ctx.length < 256) (hm : msg.length < 0x100000)
    (F : SepProp)
    (hpc : s.pc = apiEntry .shake f) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = ctxAddr f + BitVec.ofNat 64 ctx.length)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ctx.length)
    (hx30 : s.readReg64 (.gpr 30#5) = afterSign .shake f) :
    SepWP Harness.Text.mainProg 0x213318#64 s
      (stackFrameAt s.sp (depth f) ∗ ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
       (ctxAddr f ↦ₛ ctx) ∗ HeapAt 0 ∗ (keyMem f sk rnd ∗ memRegion s.sp 24 ∗ F))
      (finalPost s (result f msg ctx sk rnd)) := by
  refine context .shake f (padding f) (by cases f <;> decide) s msg ctx hctx hm _ _ _ hpc hrun hal hx0 hx1 hx2 hx3 hx30 ?_
  intro s1 pm off Rest hoff pc1 run1 sp1 r0 r1 r2 r3 r30 tr1
  have ha1 : s1.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    simp only [State.spAligned, sp1]
    rwa [BitVec.sub_zero] at h
  have hv := valid f
  have hb := budget f off (by unfold wcBudget at hoff; omega)
  refine call_textProg_frame core
    (x := (s1.sp, paramAddr f, pm, wcBytes msg ctx, sk, rnd, off))
    (F := spareTables f ∗ Rest ∗ F) pc1 run1 ha1 r30 ?_ ?_ ?_ ?_ ?_
  · intro R h
    cases f <;> (
      simp only [coreSpec, Sign16.sign16SpecAt, Sign24.sign24SpecAt, Sign32.sign32SpecAt,
        Sign16.sign16Spec, Sign24.sign24Spec, Sign32.sign32Spec]
      rw [sepConj_assoc, satisfies_pure_sepConj]
      refine ⟨⟨r0, r1, r2, r3, rfl, rfl, hv, hsk, hrnd, by rw [wcBytes_length]; omega, hb⟩, ?_⟩
      refine Satisfies.mono (Entails.of_eq ?_) h
      simp only [keyMem, prm, sp1, spareTables, emp_sepConj, HMsg16.HeapAt, HMsg24.HeapAt,
        HMsg32.HeapAt, HeapAt, Sign24.TypS, Sign32.TypS, Sign16.TypS, padding,
        Nat.reduceAdd, nbytes, rndAddr]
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
  refine sepWP_of_pre_eq ?_ (emit .shake f sf cap ptr (result f msg ctx sk rnd) (U ∗ spareTables f ∗ Rest ∗ F)
    _ _ pcf runf haf hc hp hs hv ?_)
  · unfold result; ac_rfl
  intro s2 pc2 run2 r0' r8' tr2 Q
  refine SepWP.done pc2 run2 ⟨run2, pc2, r0', r8', ?_⟩
  rw [tr2, trf, tr1]

abbrev request := ProcessProof.request .shake

theorem splitInput (f : Form) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 4 * nbytes f) (hrnd : rnd.length = nbytes f) :
    (0x1244640#64 ↦ₛ request f sk rnd ctx msg) =
      (0x1244640#64 ↦₈ 1#8) ∗ (0x1244641#64 ↦₈ setId .shake f) ∗
      (0x1244642#64 ↦ₛ sk) ∗ (rndAddr f ↦ₛ rnd) ∗
      (clAddr f ↦₈ BitVec.ofNat 8 ctx.length) ∗ (ctxAddr f ↦ₛ ctx) ∗
      ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) :=
  ProcessProof.splitInput .shake f sk rnd ctx msg hsk hrnd

theorem stackSplit (f : Form) (S : BitVec 64) :
    memRegion (S - BitVec.ofNat 64 (depth f + 208)) (depth f + 208) =
      stackFrameAt (S - 0xd0#64) (depth f) ∗ memRegion (S - 0xd0#64) 24 ∗
      memRegion (S - 0xb8#64) 168 ∗ memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 :=
  ProcessProof.stackSplit (depth f) (by cases f <;> decide) S

abbrev initial (f : Form) (S : BitVec 64) : SepProp :=
  ROSet (table .shake f) (jump .shake f) ∗ (prm f ∗ (TypS ∗
    (memRegion (S - BitVec.ofNat 64 (depth f + 208)) (depth f + 208) ∗ (HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)))))

set_option maxRecDepth 100000 in
theorem init (f : Form) {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ initial f s0.sp := by
  have h := ro64_intro hload 0x2001c0#64 0x300000000#64 (by decide) (by decide)
    Vfy16.forsTyp_eq_elf (bss_stack_intro hload hinfo (depth f + 208) (by cases f <;> decide))
  cases f
  · exact roSet_intro hload 0x2001a8#64 0x384#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_128s_intro hload h)
  · exact roSet_intro hload 0x2001ac#64 0x264#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_128f_intro hload h)
  · exact roSet_intro hload 0x2001b0#64 0x444#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_192s_intro hload h)
  · exact roSet_intro hload 0x2001b4#64 0x144#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_192f_intro hload h)
  · exact roSet_intro hload 0x2001b8#64 0x3e4#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_256s_intro hload h)
  · exact roSet_intro hload 0x2001bc#64 0x84#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_256f_intro hload h)

private abbrev tables (f : Form) :=
  prm f ∗ Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ TypS ∗ rc

private theorem publicCall (f : Form) (core : Core f) :
    ProcessProof.Run .shake f (params f) (depth f) (tables f) := by
  intro s msg ctx sk rnd hsk hrnd hctx hm F pc run0 al x0 x1 x2 x3 lr
  refine sepWP_of_pre_eq ?_ (run f core s msg ctx sk rnd hsk hrnd hctx hm F pc run0 al x0 x1 x2 x3 lr)
  unfold keyMem ProcessProof.keyMem tables
  ac_rfl

private theorem startMem (f : Form) (sp : BitVec 64) :
    initial f sp = ProcessProof.initial .shake f (depth f) (tables f) sp := by
  unfold initial ROSet ProcessProof.initial tables
  ac_rfl

theorem fromEntry (f : Form) (core : Core f) (s : State) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 4 * nbytes f) (hrnd : rnd.length = nbytes f) (hctx : ctx.length < 256)
    (hlen : prefixLen f + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = request f sk rnd ctx msg) :
    SepWP Harness.Text.mainProg 0x213318#64 s (initial f s.sp)
      (finalPost s (result f msg ctx sk rnd)) := by
  rw [startMem]
  exact ProcessProof.fromEntry .shake f (params f) (depth f) (tables f) (by cases f <;> decide)
    (publicCall f core) s sk rnd ctx msg hsk hrnd hctx hlen hpc hrun hal hfd hin

/-- Canonical harness request, with arbitrary 4n-byte private key, n-byte
additional randomness, context and message fitting the input buffer. -/
abbrev Pre (f : Form) (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ sk rnd ctx msg : List (BitVec 8), sk.length = 4 * nbytes f ∧ rnd.length = nbytes f ∧
    ctx.length < 256 ∧ prefixLen f + ctx.length + msg.length < 0x100000 ∧
    inputs.stdin = request f sk rnd ctx msg

/-- The complete byte stream is the value returned by FIPS 205 Algorithm 22. -/
abbrev Post (f : Form) (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ sk rnd ctx msg : List (BitVec 8), sk.length = 4 * nbytes f → rnd.length = nbytes f → ctx.length < 256 →
    inputs.stdin = request f sk rnd ctx msg →
    _root_.Spec.slhSign (params f) msg ctx sk rnd = some out.stdout

theorem request_inj {f : Form} {sk rnd ctx msg sk' rnd' ctx' msg' : List (BitVec 8)}
    (hsk : sk.length = sk'.length) (hrnd : rnd.length = rnd'.length) (hc : ctx.length < 256)
    (hc' : ctx'.length < 256)
    (h : request f sk rnd ctx msg = request f sk' rnd' ctx' msg') :
    sk = sk' ∧ rnd = rnd' ∧ ctx = ctx' ∧ msg = msg' :=
  ProcessProof.request_inj (g := .shake) (f := f) hsk hrnd hc hc' h

theorem correct (f : Form) (core : Core f) : ElfCorrect Harness.elfBytes (Pre f) (Post f) := by
  refine ProcessProof.correct .shake f (params f) (depth f) (tables f) (by cases f <;> decide)
    ?_ (publicCall f core)
  intro inputs s0 hload hinfo
  rw [← startMem]
  exact init f hload hinfo

end Harness.Main.Sign
