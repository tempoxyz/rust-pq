/-
Whole-ELF verify correctness for SLH-DSA-SHA2-256f: from the ELF entry, for stdin
`[2, 5] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg`, the harness exits with code 0 and prints the
one byte FIPS 205's `slh_verify` returns for SHA2-256f.
-/
import Harness.Main.Verify128f
import Harness.Main.VerifyStepsSha2
import Harness.Main.VerifySha2Init
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup KeccakBin KeccakBin.Round
  Harness.Sponge.Finish Harness.Adrs Harness.MemOps Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Main

arm64_proof_prelude

theorem prmR_Sha2_256f_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) {Q : SepProp} (hQ : s0.mem ⊨ Q) :
    s0.mem ⊨ Harness.Shake.Vfy16.PrmR 0x2006b8#64 32 _root_.Spec.sha2_256f.m _root_.Spec.sha2_256f.h
      _root_.Spec.sha2_256f.d _root_.Spec.sha2_256f.hp _root_.Spec.sha2_256f.a _root_.Spec.sha2_256f.k ∗ Q :=
  prmR_intro hload _ _ _ _ _ _ _ _ (by decide) (by decide) (by rfl_kernel) (by rfl_kernel)
    (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) hQ

/-- The stack scratch below the initial `sp` (`S`) for the SHA2-256f verify path (a 10528-byte
verifier frame). -/
theorem vstack_split_Sha2_256f (S : BitVec 64) :
    memRegion (S - 10736#64) 10736 =
      stackFrameAt (S - 0xd0#64) 10528 ∗ memRegion (S - 0xd0#64) 1 ∗ memRegion (S - 0xcf#64) 191 ∗
      memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion (S - 0xd0#64) 10528 (by decide),
    show S - 0xd0#64 - BitVec.ofNat 64 10528 = S - 10736#64 by bv_omega]
  rw [memRegion_split' (b := S - 10736#64) (N := 10736) (n := 10528) (k := 208) (b' := S - 0xd0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 1) (k := 207) (b' := S - 0xcf#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xcf#64) (N := 207) (n := 191) (k := 16) (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := S - 0x8#64) rfl (by bv_omega) (by decide)]

theorem vframe_split_Sha2_256f (T : BitVec 64) :
    stackFrameAt T 96 = memRegion (T - 96#64) 80 ∗ memRegion (T - 0x10#64) 8 ∗ memRegion (T - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion T 96 (by decide), show T - BitVec.ofNat 64 96 = T - 96#64 from rfl]
  rw [memRegion_split' (b := T - 96#64) (N := 96) (n := 80) (k := 16) (b' := T - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := T - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := T - 0x8#64) rfl (by bv_omega) (by decide)]

/-- The verify request bytes in the input buffer (SHA2-256f sizes). -/
theorem vinp_split_Sha2_256f (S : BitVec 8) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 64)
    (hsig : sig.length = 49856) :
    (0x1244640#64 ↦ₛ vIn S pk sig ctx msg) =
      (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ S) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244682#64 ↦ₛ sig) ∗
      (0x1250942#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ (0x1250943#64 ↦ₛ ctx) ∗
      ((0x1250943#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) := by
  simp only [vIn, List.append_assoc, List.cons_append, List.nil_append, pointsToBytes_cons,
    pointsToBytes_append, hpk, hsig, BitVec.reduceAdd]

/-- The SHA2-256f parameter structure at `0x2006b8`. -/
abbrev PrmSha2_256f : SepProp := Harness.Shake.Vfy16.PrmR 0x2006b8#64 32 _root_.Spec.sha2_256f.m
  _root_.Spec.sha2_256f.h _root_.Spec.sha2_256f.d _root_.Spec.sha2_256f.hp _root_.Spec.sha2_256f.a _root_.Spec.sha2_256f.k

/-- What the verify path holds at the ELF entry (sizes for SHA2-256f). -/
abbrev VPreSha2_256f (S : BitVec 64) : SepProp :=
  (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ PrmSha2_256f ∗ Harness.Sha2.Vfy32.Constants ∗
    memRegion (S - 10736#64) 10736 ∗ HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)

set_option maxHeartbeats 16000000 in
/-- From the ELF entry (`0x212de0`) to the `exit_group(0)` `svc` at `0x214138`, for the
SHA2-256f verify request on stdin: the verify result byte has just been written to stdout. -/
theorem main_wp_vSha2_256f (s : State) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 64)
    (hsig : sig.length = 49856) (hctx : ctx.length < 256)
    (hlen : 49923 + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hlo : 10736 ≤ s.sp.toNat) (hhi : s.sp.toNat ≤ 2 ^ 48)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = vIn 5#8 pk sig ctx msg) :
    SepWP Harness.Text.mainProg 0x214138#64 s (VPreSha2_256f s.sp)
      (fun sf _ => sf.status = .Running ∧ sf.pc = 0x214138#64 ∧
        sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
        sf.trace = s.trace ++ TraceEvent.ofBytes .stdout
          [vByte (_root_.Spec.slhVerify _root_.Spec.sha2_256f msg sig ctx pk)]) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  unfold VPreSha2_256f
  rw [vstack_split_Sha2_256f s.sp]
  generalize hPr : PrmSha2_256f = Pr
  generalize hFT : Harness.Sha2.Vfy32.Constants = FT
  generalize hK : (Pr ∗ FT ∗ HeapAt 0 ∗ stackFrameAt (s.sp - 0xd0#64) 10528 ∗
    memRegion (s.sp - 0xd0#64) 1 ∗ memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
      ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ K))
    (by ac_rfl) ?_
  have hinlen : (vIn 5#8 pk sig ctx msg).length = 49923 + ctx.length + msg.length := by
    simp [vIn, hpk, hsig]; omega
  refine read_wp s1 (vIn 5#8 pk sig ctx msg) _ (by rw [hinlen]; omega) (by rw [hinlen]; omega)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' htr2
  rw [vinp_split_Sha2_256f 5#8 pk sig ctx msg hpk hsig]
  generalize hD : ((0x1244640#64 + BitVec.ofNat 64 (vIn 5#8 pk sig ctx msg).length) ↦ₛ
    List.drop (vIn 5#8 pk sig ctx msg).length (List.replicate 0x100000 0#8)) = D
  generalize hR : ((0x1244642#64 ↦ₛ pk) ∗ (0x1244682#64 ↦ₛ sig) ∗ (0x1250943#64 ↦ₛ ctx) ∗
    ((0x1250943#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg)) = Rq
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 5#8) ∗
      (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ (0x1250942#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗
      (Rq ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K))
    (by rw [← hR]; ac_rfl) ?_
  have hcl : (BitVec.ofNat 8 ctx.length).toNat = ctx.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hLn : (BitVec.ofNat 64 (vIn 5#8 pk sig ctx msg).length).toNat = 49923 + ctx.length + msg.length := by
    rw [BitVec.toNat_ofNat, hinlen]; omega
  refine vdispS5_wp s2 (BitVec.ofNat 8 ctx.length) _ _ _ _ hpc2 hrun2 h9' (by rw [hcl, hLn]; omega)
    (by rw [hLn]; omega) ?_
  intro s3 hpc3 hrun3 hsp3 hx0 hx1 hx2 hx3 hx4 hx5 hx30 htr3 _
  rw [ze_ofNat8 _ hctx] at hx1 hx2 hx5
  have hx2' : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length := by
    rw [hx2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_sub, hLn]
    simp only [BitVec.toNat_ofNat]; omega
  have hS3 : s3.sp = s.sp - 0xd0#64 := by rw [hsp3, hsp2, hsp1]
  have hal3 : s3.spAligned = true := by
    simp only [State.spAligned, hS3]; exact aligned_of _ _ hal rfl
  subst hK hR hPr hFT
  generalize hF : ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 5#8) ∗
      (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ (0x1250942#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ D ∗
      ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ memRegion (s.sp - 0xd0#64) 1 ∗
      memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8) = F
  refine sepWP_of_pre_eq (P' := PrmSha2_256f ∗ ((0x1250943#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
      (0x1250943#64 ↦ₛ ctx) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244682#64 ↦ₛ sig) ∗
      Harness.Sha2.Vfy32.Constants ∗ HeapAt 0 ∗ stackFrameAt s3.sp 10528 ∗ F)
    (by rw [hS3, ← hF]; ac_rfl) ?_
  refine call_textProg_frame Harness.Sha2.Vfy32.vfy32_ok
    (x := (_root_.Spec.sha2_256f, 0x2006b8#64, 0x1250943#64 + BitVec.ofNat 64 ctx.length, 0x1250943#64,
      msg, ctx, sig, pk, 0)) (F := F) hpc3 hrun3 hal3 hx30 ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Harness.Sha2.Vfy32.vfy32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    have valid : Harness.Sha2.Vfy32.Profile _root_.Spec.sha2_256f :=
      ⟨rfl, rfl, by constructor <;> decide, by decide, by decide, by decide⟩
    refine ⟨⟨hx0, hx1, hx2', hx3, hx4, hx5, valid, hpk, hsig, hctx, by omega, ?_⟩,
      by simpa only [sepConj_assoc] using hm⟩
    show 0 + (64 + 3 * ctx.length + msg.length) + 14500 + 1800 * 17 ≤ 0x1000000
    omega
  · intro R' sf _ h
    simp only [Harness.Sha2.Vfy32.vfy32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Harness.Sha2.Vfy32.vfy32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [Harness.Sha2.Vfy32.vfy32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpcf hrunf hspf _ htrf
    simp only [Harness.Sha2.Vfy32.vfy32Spec]
    rw [sepConj_assoc]
    refine SepWP.pure_elim fun hr => ?_
    rw [hS3, vframe_split_Sha2_256f, ← hF]
    have hspf' : sf.sp = s.sp - 0xd0#64 := by rw [hspf, hS3]
    have half : sf.spAligned = true := by
      simp only [State.spAligned, hspf']; exact aligned_of _ _ hal rfl
    have hva : sf.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT := by
      rw [hspf']; unfold Arm64.USER_VA_LIMIT; bv_omega
    refine sepWP_of_pre_eq ?_ (voutS5_wp sf _ hva
      (memRegion (sf.sp - 96#64) 80 ∗ memRegion (sf.sp - 0x8#64) 8 ∗ anyHeap ∗
       (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 5#8) ∗
       (0x2001a4#64 ↦₃₂ᵣ 0x324#32) ∗ (0x1250942#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ D ∗
       ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ memRegion (s.sp - 0xcf#64) 191 ∗
       memRegion (s.sp - 0x8#64) 8) _ hpcf hrunf half hr ?_)
    · rw [hspf']; ac_rfl
    intro s4 hpc4 hrun4 _ htr4 hx04 hx84
    refine SepWP.done hpc4 hrun4 ⟨hrun4, hpc4, hx04, hx84, ?_⟩
    rw [htr4, htrf, htr3, htr2, htr1, vByte_eq]

set_option maxRecDepth 100000 in
/-- The SHA2-256f verify path's memory at the ELF entry. -/
theorem init_vSha2_256f {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ VPreSha2_256f s0.sp :=
  ro32_intro hload 0x2001a4#64 0x324#32 (by decide) (by decide) (by rfl_kernel)
    (prmR_Sha2_256f_intro hload
      (vconstants32_intro hload (bss_stack_intro hload hinfo 10736 (by decide))))

/-- Inputs the SHA2-256f verify proof covers: a valid process whose stdin is a verify request
`[2, 5] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg` (64-byte key, 49856-byte signature, a context
under 256 bytes) that fits the harness's 1 MiB input buffer. -/
abbrev VerifyPreSha2_256f (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ pk sig ctx msg : List (BitVec 8), pk.length = 64 ∧ sig.length = 49856 ∧
    ctx.length < 256 ∧ 49923 + ctx.length + msg.length < 0x100000 ∧
    inputs.stdin = vIn 5#8 pk sig ctx msg

/-- What the harness prints for that request: one byte, `1` exactly when FIPS 205's `slh_verify`
for SLH-DSA-SHA2-256f accepts, else `0`. -/
abbrev VerifySpecPostSha2_256f (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ pk sig ctx msg : List (BitVec 8), pk.length = 64 → sig.length = 49856 → ctx.length < 256 →
    inputs.stdin = vIn 5#8 pk sig ctx msg →
    out.stdout = [vByte (_root_.Spec.slhVerify _root_.Spec.sha2_256f msg sig ctx pk)]

set_option maxHeartbeats 4000000 in
/-- **Whole-ELF verify correctness against FIPS 205 (SHA2-256f)**: run from the ELF entry under
`Program.pureMem`, for every valid process whose stdin is a SHA2-256f verify request, the
harness exits with code 0, no signal, and stdout exactly the one byte `slh_verify` returns. -/
theorem verify_correct_spec_sha2_256f : ElfCorrect Harness.elfBytes VerifyPreSha2_256f VerifySpecPostSha2_256f := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, pk, sig, ctx, msg, hpk, hsig, hctx, hlen, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init_vSha2_256f hload hinfo
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hlo : 10736 ≤ s0.sp.toNat := by
    have h1 := hinfo.stackBase_floor
    have h2 := hinfo.sp0_headroom.2
    rw [hinfo.s0_sp]; unfold STACK_BASE_MIN at h1; omega
  have hhi : s0.sp.toNat ≤ 2 ^ 48 := by
    obtain ⟨_, _, h3, h4, h5, h6, _, _, h9⟩ := hinfo.addrs_nat
    have h10 := hinfo.stackTop_align.2.2
    rw [hinfo.s0_sp]; unfold TASK_SIZE at h10; omega
  have hwp := main_wp_vSha2_256f s0 pk sig ctx msg hpk hsig hctx hlen (by rw [hinfo.s0_pc]; rfl)
    hinfo.s0_status hal hlo hhi (by rw [hinfo.s0_fs]; exact stdinFd_init inputs)
    (by rw [hinfo.s0_fs]; exact hstdin)
  refine ElfImageCorrect.of_noHooks_exits_with (Program.NoHooks.of_eq_none rfl rfl) hload
    (codeLoaded hload) ?_
  refine exits_with_of_reaches_pc (SepWP.to_reaches_pc hwp (R := emp) (by rw [sepConj_emp]; exact hm))
    (fun sm hpcm hrunm hmid => ?_)
  obtain ⟨_, _, _, _, hx0, hx8, htr⟩ := hmid
  refine exits_with_step hrunm
    (by rw [hpcm]; exact Program.fetch_of_hasCode_decodeAt 6 vout_hasCode (by rfl) (by rfl)) ?_
  rw [show BitVec.extractLsb' 5 16 3556769793#32 = 0#16 from by decide, Program.evalInst_svc0,
    show Harness.Text.mainProg.svc = Syscall.standard from rfl,
    evalSvc_standard, ← show execSyscall = Syscall.standard from rfl,
    execSyscall_exit_group sm (by simpa using hx8)]
  refine exits_with_refl (by simp [hx0]) ?_
  intro pk' sig' ctx' msg' hpk' hsig' hctx' hstdin'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vIn_inj (by rw [hpk, hpk']) (by rw [hsig, hsig']) hctx hctx'
    (hstdin ▸ hstdin')
  simp only [ProcessOutcome.ofState]
  rw [show (sm.setStatus (.Exited (sm.readReg64 .x0))).trace = sm.trace from rfl, htr,
    hinfo.s0_trace, stdout_ofBytes1]
  all_goals simp [ProcessOutcome.traceStreamBytes]

#print axioms verify_correct_spec_sha2_256f

end Harness.Main
