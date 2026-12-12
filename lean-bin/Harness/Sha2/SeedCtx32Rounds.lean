import Harness.Sha2.SeedCtx32Init
import Harness.Sha2.SeedCtx32Sched
import Harness.Sha2.SeedCtx32Loads
import Harness.Sha2.SeedCtx16Ok
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx32
open Harness.Alloc Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem arr0 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    cellsO p 0 (arr (Spec.SHA256.blockWords ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ List.replicate 32 0#8)) 0) =
      ((p ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
       ((p + 8#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗
       ((p + 16#64) ↦₆₄ ((b20 ++ b21 ++ b22 ++ b23) ++ (b16 ++ b17 ++ b18 ++ b19))) ∗
       ((p + 24#64) ↦₆₄ ((b28 ++ b29 ++ b30 ++ b31) ++ (b24 ++ b25 ++ b26 ++ b27))) ∗
       ((p + 32#64) ↦₆₄ 0#64) ∗
       ((p + 40#64) ↦₆₄ 0#64) ∗
       ((p + 48#64) ↦₆₄ 0#64) ∗
       ((p + 56#64) ↦₆₄ 0#64) ∗
       ((p + 64#64) ↦ₛ List.replicate 192 0#8)) := by
  rw [arr0_eq _ _ (blockWords_length _),
    show ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ List.replicate 32 0#8) = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl, blockWords64, words16]
  simp only [sepConj_assoc]
  rw [SeedCtx16.pair_r (a := p) (b := p + 4#64) rfl,
    SeedCtx16.pair_r (a := p + 8#64) (b := p + 12#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 16#64) (b := p + 20#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 24#64) (b := p + 28#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 32#64) (b := p + 36#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 40#64) (b := p + 44#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 48#64) (b := p + 52#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 56#64) (b := p + 60#64) (by rw [BitVec.add_assoc]; rfl)]
  rfl


abbrev initialBlock (seed : List (BitVec 8)) := seed ++ List.replicate 32 0#8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem shaRounds (s : State) (pk : BitVec 64) (seed : List (BitVec 8)) (hlen : seed.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2245f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hpk : s.readReg64 (.gpr 20#5) = pk)
    (hp : s.readReg64 (.gpr 21#5) = s.sp + 288#64)
    (next : ∀ (sf : State) (r : Spec.SHA256.State),
      rounds (Spec.SHA256.schedule (initialBlock seed)) st0 64 = r →
      sf.pc = 0x22489c#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      RegsC sf r → HC sf → sf.readReg64 (.gpr 5#5) = BitVec.setWidth 64 r.2.1 →
      sf.readReg64 (.gpr 2#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      KeepRegsV [19#5,20#5] s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion s.sp 32 ∗ memRegion (s.sp + 224#64) 256 ∗ (pk ↦ₛ seed) ∗ KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 32 ∗ memRegion (s.sp + 224#64) 64 ∗
       ((s.sp + 288#64) ↦ₛ List.replicate 192 0#8) ∗ (pk ↦ₛ seed) ∗ KTab ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, seed = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] :=
    match seed, hlen with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  obtain ⟨wl, hw⟩ : ∃ wl, wl = Spec.SHA256.schedule ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ List.replicate 32 0#8) := ⟨_,rfl⟩
  have hl : wl.length = 64 := by rw [hw, schedule_length]
  have harr : arr (Spec.SHA256.blockWords ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ List.replicate 32 0#8)) 48 = wl.map some := by
    rw [hw]
    show ((Spec.SHA256.schedule ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ List.replicate 32 0#8) ++ List.replicate 0 0#32).map some) = _
    simp
  rw [memRegion_split' (b := s.sp) (N := 32) (n := 8) (k := 24) (b' := s.sp + 8#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 8#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 16#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 16#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 224#64) (N := 64) (n := 8) (k := 56) (b' := s.sp + 232#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 232#64) (N := 56) (n := 8) (k := 48) (b' := s.sp + 240#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 240#64) (N := 48) (n := 8) (k := 40) (b' := s.sp + 248#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 248#64) (N := 40) (n := 8) (k := 32) (b' := s.sp + 256#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 256#64) (N := 32) (n := 8) (k := 24) (b' := s.sp + 264#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 264#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 272#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 272#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 280#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun v7 => ?_
  refine SepWP.exists_elim fun v6 => ?_
  refine SepWP.exists_elim fun v5 => ?_
  refine SepWP.exists_elim fun v4 => ?_
  refine SepWP.exists_elim fun v3 => ?_
  refine SepWP.exists_elim fun v2 => ?_
  refine SepWP.exists_elim fun v1 => ?_
  refine SepWP.exists_elim fun v0 => ?_
  refine SepWP.exists_elim fun u3 => ?_
  refine SepWP.exists_elim fun u2 => ?_
  refine SepWP.exists_elim fun u1 => ?_
  refine SepWP.exists_elim fun u0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (loads s pk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 u0 u1 u2 u3 v0 v1 v2 v3 v4 v5 v6 v7
    (((s.sp + 288#64) ↦ₛ List.replicate 192 0#8) ∗ KTab ∗ F) _ _ hpc hrun hal hpk ?_)
  · frame_perm
  intro s2 pc2 run2 al2 sp2 hx8 k2 z0 z1 z2 z3 w0 w1 w2 w3 hw0 hw1 hw2 hw3
  subst hw0 hw1 hw2 hw3
  let J := (pk ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (s.sp ↦₆₄ z0) ∗
       ((s.sp + 8#64) ↦₆₄ z1) ∗
       ((s.sp + 16#64) ↦₆₄ z2) ∗
       ((s.sp + 24#64) ↦₆₄ z3) ∗ F
  refine Harness.Sha2.Sched.pre_eq ?_ (sched_loop (s.sp + 224#64) (Spec.SHA256.blockWords ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ List.replicate 32 0#8))
    (blockWords_length _) 48 0 s2 (KTab ∗ J) _ _ rfl (by decide) pc2 run2 al2 ?_ hx8 ?_)
  · rw [arr0]; simp only [J, BitVec.add_assoc, BitVec.reduceAdd]; frame_perm
  · rw [k2.1 21#5 (by decide),hp]; bv_omega
  intro s3 pc3 run3 al3 sp3 k3
  refine init s3 _ _ _ pc3 run3 al3 ?_
  intro s4 pc4 run4 al4 sp4 h3 h4 h15 r4 hc4 k4
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s.sp + 224#64) wl hl st0 64 0 s4 J _ _
    rfl (by decide) pc4 run4 al4 h3 (by rw [h4,sp3,sp2]) h15 r4 ?_)
  · rw [harr]; frame_perm
  intro sf pcf runf alf spf r h5 h2 k5
  refine SepWP.weaken_pre ?_ (next sf (rounds wl st0 64) (by rw [hw])
    pcf runf alf (spf.trans (sp4.trans (sp3.trans sp2))) r (hc4.of_keep k5) h5 h2
    ((((k2.mono (rs' := [19#5,20#5]) (by decide)).trans (k3.mono (by decide))).trans
      (k4.mono (by decide))).trans (k5.mono (by decide))).toV)
  rw [cellsO_enc32]
  simp only [J, Nat.mul_zero, BitVec.add_zero]
  sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := s.sp + 224#64)
    (by rw [enc32_length, hl] : (enc32 wl).length = 256))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion s.sp z0)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 8#64) z1)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 16#64) z2)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 24#64) z3)
  rw [memRegion_split' (b := s.sp) (N := 32) (n := 8) (k := 24) (b' := s.sp + 8#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 8#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 16#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 16#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.SeedCtx32
