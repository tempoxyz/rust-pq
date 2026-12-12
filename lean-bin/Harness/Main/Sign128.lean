/-
Composition at the real SHAKE-128s/f call sites. The only named callee
argument of the final lemma is the internal signer, closed in Sign.lean.
-/
import Harness.Main.SignApi
import Harness.Main.Verify128s
import Harness.Shake.Sign16Contract

open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup
  KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.Alloc Harness.Shake
  Harness.Shake.Sign16

namespace Harness.Main.Sign

arm64_proof_prelude

abbrev params (f : Bool) : _root_.Spec.Params :=
  if f then _root_.Spec.shake_128f else _root_.Spec.shake_128s

abbrev prm (f : Bool) : SepProp :=
  Vfy16.PrmR (paramAddr f) 16 (params f).m (params f).h (params f).d
    (params f).hp (params f).a (params f).k

abbrev Core (f : Bool) : Prop :=
  subroutine_ok Harness.Text.textProg 0x22a0e8#64 (sign16SpecAt (params f))

abbrev keyMem (f : Bool) (sk rnd : List (BitVec 8)) : SepProp :=
  prm f ∗ (0x1244642#64 ↦ₛ sk) ∗ (0x1244682#64 ↦ₛ rnd) ∗
    Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ TypS ∗ rc

abbrev result (f : Bool) (msg ctx sk rnd : List (BitVec 8)) :=
  _root_.Spec.slhSignInternal (params f) (wcBytes msg ctx) sk rnd

abbrev finalPost (s : State) (sig : List (BitVec 8)) (sf : State) (_ : SepProp) : Prop :=
  sf.status = .Running ∧ sf.pc = 0x213318#64 ∧
  sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
  sf.trace = s.trace ++ TraceEvent.ofBytes .stdout sig

set_option maxRecDepth 100000 in
theorem budget (f : Bool) (off : Nat) (hoff : off ≤ 0x200000) :
    let p := params f
    off + p.m + 48 * p.k + 200 + 7 * (p.k * (16 + 16 * p.a)) + p.d * sgW p +
      p.d * (560 + 16 * p.hp) ≤ 0x1000000 := by
  cases f <;> simp [params, _root_.Spec.shake_128s, _root_.Spec.shake_128f, _root_.Spec.sha2_128s, _root_.Spec.sha2_128f, sgW] <;> omega

set_option maxHeartbeats 16000000 in
theorem run (f : Bool) (core : Core f) (s : State) (msg ctx sk rnd : List (BitVec 8))
    (hsk : sk.length = 64) (hrnd : rnd.length = 16)
    (hctx : ctx.length < 256) (hm : msg.length < 0x100000)
    (F : SepProp)
    (hpc : s.pc = apiEntry f) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = 0x1244693#64 + BitVec.ofNat 64 ctx.length)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ctx.length)
    (hx30 : s.readReg64 (.gpr 30#5) = afterSign f) :
    SepWP Harness.Text.mainProg 0x213318#64 s
      (stackFrameAt s.sp 10768 ∗ ((0x1244693#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
       (0x1244693#64 ↦ₛ ctx) ∗ HeapAt 0 ∗ (keyMem f sk rnd ∗ memRegion s.sp 24 ∗ F))
      (finalPost s (result f msg ctx sk rnd)) := by
  refine context f s msg ctx hctx hm _ _ _ hpc hrun hal hx0 hx1 hx2 hx3 hx30 ?_
  intro s1 pm off Rest hoff pc1 run1 sp1 r0 r1 r2 r3 r30 tr1
  have ha1 : s1.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    simp only [State.spAligned, sp1]
    rwa [BitVec.sub_zero] at h
  have hv : (params f).Valid := by
    cases f
    · exact Vfy16.shake_128s_valid
    · exact Vfy16.shake_128f_valid
  have hb := budget f off (by unfold wcBudget at hoff; omega)
  refine call_textProg_frame core
    (x := (s1.sp, paramAddr f, pm, wcBytes msg ctx, sk, rnd, off))
    (F := Rest ∗ F) pc1 run1 ha1 r30 ?_ ?_ ?_ ?_ ?_
  · intro R h
    simp only [sign16SpecAt, sign16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨r0, r1, r2, r3, by cases f <;> rfl, by cases f <;> rfl, hv, hsk, hrnd,
      by rw [wcBytes_length]; omega, hb⟩, ?_⟩
    refine Satisfies.mono (Entails.of_eq ?_) h
    simp only [keyMem, prm, sp1, HMsg16.HeapAt, HeapAt]
    ac_rfl
  · intro R' sf _ h
    simp only [sign16SpecAt, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [sign16SpecAt, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [sign16SpecAt, satisfies_pure_sepConj] at h
    exact h.1
  intro sf pcf runf spf _ trf
  have haf : sf.spAligned = true := by unfold State.spAligned at *; rwa [spf]
  simp only [sign16SpecAt, OutSig, sepExists_sepConj_left]
  refine SepWP.exists_elim fun cap => SepWP.exists_elim fun ptr =>
    SepWP.exists_elim fun tmp => SepWP.exists_elim fun U => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun ⟨hc, hp, hs, hv⟩ => ?_
  rw [← spf, sepConj_assoc]
  refine SepWP.weaken_pre (sepConj_mono_left (pointsTo64_entails_memRegion _ _)) ?_
  refine sepWP_of_pre_eq ?_ (emit f sf cap ptr (result f msg ctx sk rnd) (U ∗ Rest ∗ F)
    _ _ pcf runf haf hc hp hs hv ?_)
  · unfold result; ac_rfl
  intro s2 pc2 run2 r0' r8' tr2 Q
  refine SepWP.done pc2 run2 ⟨run2, pc2, r0', r8', ?_⟩
  rw [tr2, trf, tr1]

abbrev request (f : Bool) (sk rnd ctx msg : List (BitVec 8)) : List (BitVec 8) :=
  [1#8, setId f] ++ sk ++ rnd ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ msg

theorem splitInput (f : Bool) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 64) (hrnd : rnd.length = 16) :
    (0x1244640#64 ↦ₛ request f sk rnd ctx msg) =
      (0x1244640#64 ↦₈ 1#8) ∗ (0x1244641#64 ↦₈ setId f) ∗
      (0x1244642#64 ↦ₛ sk) ∗ (0x1244682#64 ↦ₛ rnd) ∗
      (0x1244692#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ (0x1244693#64 ↦ₛ ctx) ∗
      ((0x1244693#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) := by
  simp only [request, List.append_assoc, List.cons_append, List.nil_append, pointsToBytes_cons,
    pointsToBytes_append, hsk, hrnd, BitVec.reduceAdd]

theorem stackSplit (S : BitVec 64) :
    memRegion (S - 10976#64) 10976 =
      stackFrameAt (S - 0xd0#64) 10768 ∗ memRegion (S - 0xd0#64) 24 ∗
      memRegion (S - 0xb8#64) 168 ∗ memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion (S - 0xd0#64) 10768 (by decide),
    show S - 0xd0#64 - BitVec.ofNat 64 10768 = S - 10976#64 by bv_omega]
  rw [memRegion_split' (b := S - 10976#64) (N := 10976) (n := 10768) (k := 208)
      (b' := S - 0xd0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 24) (k := 184)
      (b' := S - 0xb8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xb8#64) (N := 184) (n := 168) (k := 16)
      (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8)
      (b' := S - 8#64) rfl (by bv_omega) (by decide)]

abbrev initial (f : Bool) (S : BitVec 64) : SepProp :=
  ROSet (table f) (jump f) ∗ (prm f ∗ (TypS ∗
    (memRegion (S - 10976#64) 10976 ∗ (HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)))))

set_option maxRecDepth 100000 in
theorem init (f : Bool) {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ initial f s0.sp := by
  have h := ro64_intro hload 0x2001c0#64 0x300000000#64 (by decide) (by decide)
    Vfy16.forsTyp_eq_elf (bss_stack_intro hload hinfo 10976 (by decide))
  cases f
  · exact roSet_intro hload 0x2001a8#64 0x384#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_128s_intro hload h)
  · exact roSet_intro hload 0x2001ac#64 0x264#32 (by decide) (by decide) (by rfl_kernel)
      (prmR_128f_intro hload h)

set_option maxHeartbeats 16000000 in
theorem fromEntry (f : Bool) (core : Core f) (s : State) (sk rnd ctx msg : List (BitVec 8))
    (hsk : sk.length = 64) (hrnd : rnd.length = 16) (hctx : ctx.length < 256)
    (hlen : 83 + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = request f sk rnd ctx msg) :
    SepWP Harness.Text.mainProg 0x213318#64 s (initial f s.sp)
      (finalPost s (result f msg ctx sk rnd)) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  simp only [initial, ROSet]
  rw [stackSplit s.sp]
  generalize hK : (Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ prm f ∗ TypS ∗ HeapAt 0 ∗
    stackFrameAt (s.sp - 0xd0#64) 10768 ∗ memRegion (s.sp - 0xd0#64) 24 ∗
    memRegion (s.sp - 0xb8#64) 168 ∗ memRegion (s.sp - 8#64) 8) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
    ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (table f ↦₃₂ᵣ jump f) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (table f ↦₃₂ᵣ jump f) ∗ K)) (by ac_rfl) ?_
  have hinlen : (request f sk rnd ctx msg).length = 83 + ctx.length + msg.length := by
    simp [request, hsk, hrnd]; omega
  refine read_with_base_wp s1 (request f sk rnd ctx msg) _ (by omega) (by omega)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' h10' htr2
  rw [splitInput f sk rnd ctx msg hsk hrnd]
  generalize hD : ((0x1244640#64 + BitVec.ofNat 64 (request f sk rnd ctx msg).length) ↦ₛ
    List.drop (request f sk rnd ctx msg).length (List.replicate 0x100000 0#8)) = D
  refine sepWP_of_pre_eq (P' := Header f (BitVec.ofNat 8 ctx.length) ∗
    ((0x1244642#64 ↦ₛ sk) ∗ (0x1244682#64 ↦ₛ rnd) ∗ (0x1244693#64 ↦ₛ ctx) ∗
      ((0x1244693#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗ D ∗
      ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K)) (by unfold Header; ac_rfl) ?_
  have hcl : (BitVec.ofNat 8 ctx.length).toNat = ctx.length := by rw [BitVec.toNat_ofNat]; omega
  have hLn : (BitVec.ofNat 64 (request f sk rnd ctx msg).length).toNat =
      83 + ctx.length + msg.length := by rw [BitVec.toNat_ofNat, hinlen]; omega
  refine dispatch f s2 (BitVec.ofNat 8 ctx.length) _ _ _ _ hpc2 hrun2 h9' h10'
    (by rw [hcl, hLn]; omega) (by rw [hLn]; omega) ?_
  intro s3 pc3 run3 sp3 r0 r1 r2 r3 r30 tr3
  rw [ze_ofNat8 _ hctx] at r1 r2 r3
  have r2' : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length := by
    rw [r2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_sub, hLn]
    simp only [BitVec.toNat_ofNat]; omega
  have hS3 : s3.sp = s.sp - 0xd0#64 := by rw [sp3, hsp2, hsp1]
  have hal3 : s3.sp.toNat % 16 = 0 := by rw [hS3]; bv_omega
  have hpost : finalPost s (result f msg ctx sk rnd) = finalPost s3 (result f msg ctx sk rnd) := by
    funext sf P; unfold finalPost; rw [tr3, htr2, htr1]
  rw [hpost]
  refine sepWP_of_pre_eq ?_ (run f core s3 msg ctx sk rnd hsk hrnd hctx (by omega)
    (Header f (BitVec.ofNat 8 ctx.length) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗
      memRegion (s.sp - 0xb8#64) 168 ∗ memRegion (s.sp - 8#64) 8)
    pc3 run3 hal3 (by rw [r0, sp3]) r1 r2' r3 r30)
  rw [← hK, hS3]
  unfold keyMem
  ac_rfl

/-- Canonical harness request, with arbitrary 64-byte private key, 16-byte
additional randomness, context and message fitting the input buffer. -/
abbrev Pre (f : Bool) (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ sk rnd ctx msg : List (BitVec 8), sk.length = 64 ∧ rnd.length = 16 ∧
    ctx.length < 256 ∧ 83 + ctx.length + msg.length < 0x100000 ∧
    inputs.stdin = request f sk rnd ctx msg

/-- The complete byte stream is the value returned by FIPS 205 Algorithm 22. -/
abbrev Post (f : Bool) (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ sk rnd ctx msg : List (BitVec 8), sk.length = 64 → rnd.length = 16 → ctx.length < 256 →
    inputs.stdin = request f sk rnd ctx msg →
    _root_.Spec.slhSign (params f) msg ctx sk rnd = some out.stdout

theorem request_inj {f : Bool} {sk rnd ctx msg sk' rnd' ctx' msg' : List (BitVec 8)}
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
theorem correct (f : Bool) (core : Core f) : ElfCorrect Harness.elfBytes (Pre f) (Post f) := by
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
