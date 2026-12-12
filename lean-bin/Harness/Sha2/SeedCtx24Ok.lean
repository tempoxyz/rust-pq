import Harness.Sha2.SeedCtx24Frame
import Harness.Sha2.SeedCtx24IvCall
import Harness.Sha2.SeedCtx24Pro
import Harness.Sha2.SeedCtx24Store
import Harness.Sha2.SeedCtx24Epi
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Shake.Xmss16

set_option maxHeartbeats 12000000 in
/-- Both hash states, from the incoming PK.seed and the linked constants. -/
theorem seed_ctx_ok : SeedCtxOk := by
  intro hms hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, pk, seed⟩ R s0 pc run hp al
  simp only [seedCtxSpec] at hp
  rw [sepConj_assoc, satisfies_pure_sepConj] at hp
  obtain ⟨⟨h0, h1, hlen⟩, hm⟩ := hp
  rw [frame, slots] at hm
  simp only [sepExists_sepConj_left,sepExists_sepConj_right,satisfies_sepExists] at hm
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hm⟩ := hm
  let a := s0.sp - 560#64
  let T := memRegion out 120 ∗ (pk ↦ₛ seed) ∗ Tables ∗ stackFrameAt a 1376
  let B := memRegion (a + 16#64) 24 ∗ memRegion (a + 40#64) 104 ∗ memRegion (a + 144#64) 64
  let G := memRegion a 16 ∗ B ∗ memRegion (a + 208#64) 64 ∗ T
  refine ⟨(((s0.sp - 96#64) ↦₆₄ w0) ∗
       ((s0.sp - 88#64) ↦₆₄ w1) ∗
       ((s0.sp - 80#64) ↦₆₄ w2) ∗
       ((s0.sp - 72#64) ↦₆₄ w3) ∗
       ((s0.sp - 64#64) ↦₆₄ w4) ∗
       ((s0.sp - 56#64) ↦₆₄ w5) ∗
       ((s0.sp - 48#64) ↦₆₄ w6) ∗
       ((s0.sp - 40#64) ↦₆₄ w7) ∗
       ((s0.sp - 32#64) ↦₆₄ w8) ∗
       ((s0.sp - 24#64) ↦₆₄ w9) ∗
       ((s0.sp - 16#64) ↦₆₄ w10) ∗
       ((s0.sp - 8#64) ↦₆₄ w11) ∗
        memRegion (a + 272#64) 192 ∗ G), Satisfies.mono (Entails.of_eq ?_) hm, ?_⟩
  · unfold G B T a; frame_perm
  clear hm
  refine pro hms s0 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 G _ _ pc run al ?_
  intro s1 pc1 run1 al1 sp1 out1 pk1 p21 v1
  let M := Harness.Shake.Xmss16.Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
  let D := memRegion out 120 ∗ M
  let C := (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗ stackFrameAt a 1376
  refine Harness.Sha2.Sched.pre_eq ?_ (shaRounds s1 pk seed hlen (B ∗ C ∗ D) _ _
    pc1 run1 al1 (pk1.trans h1) p21 ?_)
  · simp only [G,D,T,C,Tables,M,a,sp1]; frame_perm
  intro s2 r hr pc2 run2 al2 sp2 regs hc h5 h2 k2
  have pk2 := (k2.1 20#5 (by decide)).trans (pk1.trans h1)
  have out2 := (k2.1 19#5 (by decide)).trans (out1.trans h0)
  let L := KTab ∗ memRegion a 16 ∗ memRegion (a + 208#64) 256
  refine Harness.Sha2.Sched.pre_eq ?_ (feed hms s2 r
    (memRegion (a + 16#64) 24 ∗ (pk ↦ₛ seed) ∗ L ∗ C ∗ D)
    _ _ pc2 run2 al2 regs hc h5 h2 ?_)
  · simp only [B,L,a,sp2,sp1]; frame_perm
  intro s3 pc3 run3 al3 sp3 f k3
  refine Harness.Sha2.Sched.pre_eq ?_ (ivCall hms hmc s3 pk seed hlen (L ∗ D)
    _ _ pc3 run3 al3 ((k3.1 20#5 (by decide)).trans pk2) ?_)
  · simp only [C,a,sp3,sp2,sp1]; frame_perm
  intro s4 pc4 run4 al4 sp4 k4
  let E := memRegion (a + 16#64) 128 ∗ L ∗ C
  refine Harness.Sha2.Sched.pre_eq ?_ (store hmc s4 out pk seed hlen r hr (M ∗ E) _ _
    pc4 run4 al4 ((k4.1 19#5 (by decide)).trans ((k3.1 19#5 (by decide)).trans out2))
    ((k4.1 20#5 (by decide)).trans ((k3.1 20#5 (by decide)).trans pk2)) (f.keep k4) ?_)
  · simp only [E,C,D,a,sp4,sp3,sp2,sp1]; frame_perm
  intro s5 pc5 run5 al5 sp5 v5
  have he : s5.sp + 560#64 = s0.sp := by rw [sp5,sp4,sp3,sp2,sp1,BitVec.sub_add_cancel]
  refine Harness.Sha2.Sched.pre_eq ?_ (epi s5 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
    ((out ↦ₛ Kg24.seedBytes seed) ∗ (pk ↦ₛ seed) ∗ memRegion (a + 144#64) 64 ∗ E)
    _ pc5 run5 al5 ?_)
  · rw [he]; simp only [M,a,sp4,sp3,sp2,sp1]; frame_perm
  intro sf _ _ spf r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 vf
  refine ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, spf.trans he, ?_⟩
  · simp only [he,seedCtxSpec,E,L,C,Tables]
    sep_frame_apply Harness.Alloc.entails_frame_left (saved_frame s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)))
    rw [frame,memRegion_split' (b := a + 16#64) (N := 128) (n := 24) (k := 104) (b' := a + 40#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := a + 208#64) (N := 256) (n := 64) (k := 192) (b' := a + 272#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    exact Entails.of_eq (by unfold a; frame_perm)
  · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
      vf.trans (v5.trans (k4.2.2.trans (k3.2.2.trans (k2.2.2.trans v1))))⟩

end Harness.Sha2.SeedCtx24
