/-
Composition at all SHAKE signing call sites. Sign.lean discharges each
internal call with a proof over the same pinned executable.
-/
import Harness.Main.SignApi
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

abbrev request (f : Form) (sk rnd ctx msg : List (BitVec 8)) : List (BitVec 8) :=
  [1#8, setId .shake f] ++ sk ++ rnd ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ msg

theorem splitInput (f : Form) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 4 * nbytes f) (hrnd : rnd.length = nbytes f) :
    (0x1244640#64 ↦ₛ request f sk rnd ctx msg) =
      (0x1244640#64 ↦₈ 1#8) ∗ (0x1244641#64 ↦₈ setId .shake f) ∗
      (0x1244642#64 ↦ₛ sk) ∗ (rndAddr f ↦ₛ rnd) ∗
      (clAddr f ↦₈ BitVec.ofNat 8 ctx.length) ∗ (ctxAddr f ↦ₛ ctx) ∗
      ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) := by
  cases f <;> simp only [request, List.append_assoc, List.cons_append, List.nil_append, pointsToBytes_cons,
    pointsToBytes_append, hsk, hrnd, nbytes, ctxAddr, clAddr, rndAddr, Nat.reduceMul, BitVec.reduceAdd]

theorem stackSplit (f : Form) (S : BitVec 64) :
    memRegion (S - BitVec.ofNat 64 (depth f + 208)) (depth f + 208) =
      stackFrameAt (S - 0xd0#64) (depth f) ∗ memRegion (S - 0xd0#64) 24 ∗
      memRegion (S - 0xb8#64) 168 ∗ memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 := by
  have hd : depth f ≤ 262000 := by cases f <;> decide
  rw [stackFrameAt_eq_memRegion (S - 0xd0#64) (depth f) (by omega),
    show S - 0xd0#64 - BitVec.ofNat 64 (depth f) = S - BitVec.ofNat 64 (depth f + 208) by bv_omega]
  rw [memRegion_split' (b := S - BitVec.ofNat 64 (depth f + 208)) (N := (depth f + 208)) (n := (depth f)) (k := 208)
      (b' := S - 0xd0#64) rfl (by bv_omega) (by omega),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 24) (k := 184)
      (b' := S - 0xb8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xb8#64) (N := 184) (n := 168) (k := 16)
      (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8)
      (b' := S - 8#64) rfl (by bv_omega) (by decide)]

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

set_option maxHeartbeats 16000000 in
theorem fromEntry (f : Form) (core : Core f) (s : State) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 4 * nbytes f) (hrnd : rnd.length = nbytes f) (hctx : ctx.length < 256)
    (hlen : prefixLen f + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = request f sk rnd ctx msg) :
    SepWP Harness.Text.mainProg 0x213318#64 s (initial f s.sp)
      (finalPost s (result f msg ctx sk rnd)) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  simp only [initial, ROSet]
  rw [stackSplit f s.sp]
  generalize hK : (Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ prm f ∗ TypS ∗ HeapAt 0 ∗
    stackFrameAt (s.sp - 0xd0#64) (depth f) ∗ memRegion (s.sp - 0xd0#64) 24 ∗
    memRegion (s.sp - 0xb8#64) 168 ∗ memRegion (s.sp - 8#64) 8) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
    ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (table .shake f ↦₃₂ᵣ jump .shake f) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (table .shake f ↦₃₂ᵣ jump .shake f) ∗ K)) (by ac_rfl) ?_
  have hinlen : (request f sk rnd ctx msg).length = prefixLen f + ctx.length + msg.length := by
    simp [request, hsk, hrnd]
    cases f <;> simp [nbytes, prefixLen] <;> omega
  have hpos : 0 < prefixLen f := by cases f <;> decide
  refine read_with_base_wp s1 (request f sk rnd ctx msg) _ (by omega) (by omega)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' h10' htr2
  rw [splitInput f sk rnd ctx msg hsk hrnd]
  generalize hD : ((0x1244640#64 + BitVec.ofNat 64 (request f sk rnd ctx msg).length) ↦ₛ
    List.drop (request f sk rnd ctx msg).length (List.replicate 0x100000 0#8)) = D
  refine sepWP_of_pre_eq (P' := Header .shake f (BitVec.ofNat 8 ctx.length) ∗
    ((0x1244642#64 ↦ₛ sk) ∗ (rndAddr f ↦ₛ rnd) ∗ (ctxAddr f ↦ₛ ctx) ∗
      ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗ D ∗
      ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K)) (by unfold Header; ac_rfl) ?_
  have hcl : (BitVec.ofNat 8 ctx.length).toNat = ctx.length := by rw [BitVec.toNat_ofNat]; omega
  have hLn : (BitVec.ofNat 64 (request f sk rnd ctx msg).length).toNat =
      prefixLen f + ctx.length + msg.length := by rw [BitVec.toNat_ofNat, hinlen]; omega
  refine dispatch .shake f s2 (BitVec.ofNat 8 ctx.length) _ _ _ _ hpc2 hrun2 h9' h10'
    (by rw [hcl, hLn]; omega) (by rw [hLn]; omega) ?_
  intro s3 pc3 run3 sp3 r0 r1 r2 r3 r30 tr3
  rw [ze_ofNat8 _ hctx] at r1 r2 r3
  have r2' : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length := by
    rw [r2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_sub, hLn]
    cases f <;> simp only [prefixLen, BitVec.toNat_ofNat] at hlen ⊢ <;> omega
  have hS3 : s3.sp = s.sp - 0xd0#64 := by rw [sp3, hsp2, hsp1]
  have hal3 : s3.sp.toNat % 16 = 0 := by rw [hS3]; bv_omega
  have hpost : finalPost s (result f msg ctx sk rnd) = finalPost s3 (result f msg ctx sk rnd) := by
    funext sf P; unfold finalPost; rw [tr3, htr2, htr1]
  rw [hpost]
  refine sepWP_of_pre_eq ?_ (run f core s3 msg ctx sk rnd hsk hrnd hctx (by omega)
    (Header .shake f (BitVec.ofNat 8 ctx.length) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗
      memRegion (s.sp - 0xb8#64) 168 ∗ memRegion (s.sp - 8#64) 8)
    pc3 run3 hal3 (by rw [r0, sp3]) r1 r2' r3 r30)
  rw [← hK, hS3]
  unfold keyMem
  ac_rfl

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
    sk = sk' ∧ rnd = rnd' ∧ ctx = ctx' ∧ msg = msg' := by
  simp only [request, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at h
  obtain ⟨h1, h⟩ := List.append_inj h hsk
  obtain ⟨h2, h⟩ := List.append_inj h hrnd
  simp only [List.cons.injEq] at h
  obtain ⟨hb, h⟩ := h
  have hl : ctx.length = ctx'.length := by
    have := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_ofNat] at this
    omega
  obtain ⟨h3, h4⟩ := List.append_inj h hl
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 4000000 in
theorem correct (f : Form) (core : Core f) : ElfCorrect Harness.elfBytes (Pre f) (Post f) := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, sk, rnd, ctx, msg, hsk, hrnd, hctx, hlen, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init f hload hinfo
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hwp := fromEntry f core s0 sk rnd ctx msg hsk hrnd hctx hlen (by rw [hinfo.s0_pc]; rfl)
    hinfo.s0_status hal (by rw [hinfo.s0_fs]; exact stdinFd_init inputs)
    (by rw [hinfo.s0_fs]; exact hstdin)
  refine ElfImageCorrect.of_noHooks_exits_with (Program.NoHooks.of_eq_none rfl rfl) hload
    (codeLoaded hload) ?_
  refine exits_with_of_reaches_pc (SepWP.to_reaches_pc hwp (R := emp) (by rw [sepConj_emp]; exact hm))
    (fun sm hpcm hrunm hmid => ?_)
  obtain ⟨_, _, _, _, hx0, hx8, htr⟩ := hmid
  refine exits_with_step hrunm
    (by rw [hpcm]; exact Program.fetch_of_hasCode_decodeAt 4 swrite_hasCode (by rfl) (by rfl)) ?_
  rw [show BitVec.extractLsb' 5 16 3556769793#32 = 0#16 from by decide, Program.evalInst_svc0,
    show Harness.Text.mainProg.svc = Syscall.standard from rfl,
    evalSvc_standard, ← show execSyscall = Syscall.standard from rfl,
    execSyscall_exit_group sm (by simpa using hx8)]
  refine exits_with_refl (by simp [hx0]) ?_
  intro sk' rnd' ctx' msg' hsk' hrnd' hctx' hstdin'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := request_inj (by rw [hsk, hsk']) (by rw [hrnd, hrnd']) hctx hctx'
    (hstdin ▸ hstdin')
  simp only [ProcessOutcome.ofState]
  rw [show (sm.setStatus (.Exited (sm.readReg64 .x0))).trace = sm.trace from rfl, htr,
    hinfo.s0_trace, stdout_ofBytes1]
  simp only [_root_.Spec.slhSign, show ¬ctx.length > 255 by omega, ite_false,
    ProcessOutcome.traceStreamBytes, List.filterMap_nil, List.nil_append, result, Vfy16.wcBytes_eq_spec]

end Harness.Main.Sign
