import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Pro
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
import Harness.Shake.Fpk24Body
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 24000000 in
theorem openLocal (sp : BitVec 64) :
    memRegion sp 3696 = memRegion sp 8 ∗
       memRegion (sp + 8#64) 256 ∗
       memRegion (sp + 264#64) 8 ∗
       memRegion (sp + 272#64) 8 ∗
       memRegion (sp + 280#64) 8 ∗
       memRegion (sp + 288#64) 8 ∗
       memRegion (sp + 296#64) 8 ∗
       memRegion (sp + 304#64) 8 ∗
       memRegion (sp + 312#64) 4 ∗
       memRegion (sp + 316#64) 4 ∗
       memRegion (sp + 320#64) 216 ∗
       memRegion (sp + 536#64) 8 ∗
       memRegion (sp + 544#64) 8 ∗
       memRegion (sp + 552#64) 8 ∗
       memRegion (sp + 560#64) 8 ∗
       memRegion (sp + 568#64) 3112 ∗
       memRegion (sp + 3680#64) 8 ∗
       memRegion (sp + 3688#64) 8 := by
  rw [memRegion_split' (b := sp) (N := 3696) (n := 8) (k := 3688)
      (b' := (sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 8#64)) (N := 3688) (n := 256) (k := 3432)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 264#64)) (N := 3432) (n := 8) (k := 3424)
      (b' := (sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 3424) (n := 8) (k := 3416)
      (b' := (sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 280#64)) (N := 3416) (n := 8) (k := 3408)
      (b' := (sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 288#64)) (N := 3408) (n := 8) (k := 3400)
      (b' := (sp + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 296#64)) (N := 3400) (n := 8) (k := 3392)
      (b' := (sp + 304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 304#64)) (N := 3392) (n := 8) (k := 3384)
      (b' := (sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 312#64)) (N := 3384) (n := 4) (k := 3380)
      (b' := (sp + 316#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 316#64)) (N := 3380) (n := 4) (k := 3376)
      (b' := (sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 320#64)) (N := 3376) (n := 216) (k := 3160)
      (b' := (sp + 536#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 536#64)) (N := 3160) (n := 8) (k := 3152)
      (b' := (sp + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 544#64)) (N := 3152) (n := 8) (k := 3144)
      (b' := (sp + 552#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 552#64)) (N := 3144) (n := 8) (k := 3136)
      (b' := (sp + 560#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 560#64)) (N := 3136) (n := 8) (k := 3128)
      (b' := (sp + 568#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 568#64)) (N := 3128) (n := 3112) (k := 16)
      (b' := (sp + 3680#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 3680#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 3688#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 50000000 in
theorem enter (s : State) (d : Args)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2169bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 d.a)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k)
    (x3 : s.readReg64 (.gpr 3#5) = d.sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 d.sig.length)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x7 : s.readReg64 (.gpr 7#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x216be8#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 3792#64) →
      t.readReg64 (.gpr 5#5) = d.mdp →
      t.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp - 3792#64) 264 ∗
       (((s.sp - 3792#64) + 264#64) ↦₆₄ d.out) ∗
       (((s.sp - 3792#64) + 272#64) ↦₆₄ d.ctx) ∗
       memRegion ((s.sp - 3792#64) + 280#64) 8 ∗
       (((s.sp - 3792#64) + 288#64) ↦₆₄ d.ap) ∗
       (((s.sp - 3792#64) + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       (((s.sp - 3792#64) + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       memRegion ((s.sp - 3792#64) + 312#64) 4 ∗
       (((s.sp - 3792#64) + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion ((s.sp - 3792#64) + 320#64) 216 ∗
       (((s.sp - 3792#64) + 536#64) ↦₆₄ d.sigp) ∗
       (((s.sp - 3792#64) + 544#64) ↦₆₄ 0#64) ∗
       (((s.sp - 3792#64) + 552#64) ↦₆₄ 4#64) ∗
       (((s.sp - 3792#64) + 560#64) ↦₆₄ 0#64) ∗
       memRegion ((s.sp - 3792#64) + 568#64) 2216 ∗
       memRegion ((s.sp - 3792#64) + 2784#64) 140 ∗
       memRegion ((s.sp - 3792#64) + 2924#64) 140 ∗
       memRegion ((s.sp - 3792#64) + 3064#64) 616 ∗
       (((s.sp - 3792#64) + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       ((s.sp - 112#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 96 ∗
       memRegion (s.sp - 3792#64) 3696 ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post := by
  rw [stackFrameAt_eq_exists_pointsToWords64 s.sp 12,sepExists_sepConj_left]
  refine SepWP.exists_elim fun ws => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun hw => ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, ws = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := by
    match ws,hw with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11],_ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,rfl⟩
  rw [show s.sp - BitVec.ofNat 64 (8 * 12) = s.sp - 96#64 from rfl,
    Harness.Shake.Xmss16.saved_words]
  rw [openLocal]
  simp only [memRegion_eight (s.sp - 3792#64),
    memRegion_eight ((s.sp - 3792#64) + 264#64),
    memRegion_eight ((s.sp - 3792#64) + 272#64),
    memRegion_eight ((s.sp - 3792#64) + 288#64),
    memRegion_eight ((s.sp - 3792#64) + 296#64),
    memRegion_eight ((s.sp - 3792#64) + 304#64),
    memRegion_four ((s.sp - 3792#64) + 316#64),
    memRegion_eight ((s.sp - 3792#64) + 536#64),
    memRegion_eight ((s.sp - 3792#64) + 544#64),
    memRegion_eight ((s.sp - 3792#64) + 552#64),
    memRegion_eight ((s.sp - 3792#64) + 560#64),
    memRegion_eight ((s.sp - 3792#64) + 3680#64),
    memRegion_eight ((s.sp - 3792#64) + 3688#64),
    sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z3688 => ?_
  refine SepWP.exists_elim fun z3680 => ?_
  refine SepWP.exists_elim fun z560 => ?_
  refine SepWP.exists_elim fun z552 => ?_
  refine SepWP.exists_elim fun z544 => ?_
  refine SepWP.exists_elim fun z536 => ?_
  refine SepWP.exists_elim fun z316 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  refine SepWP.exists_elim fun z296 => ?_
  refine SepWP.exists_elim fun z288 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine SepWP.exists_elim fun z264 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  have sv : ((s.sp - 3792#64) + 3680#64) = s.sp - 112#64 := by bv_omega
  refine Harness.Sha2.Sched.pre_eq ?_ (pro s d a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a0 a1 z3680
    z0 z264 z272 z288 z296 z304 z536 z544 z552 z560 z3688 z316 g
    (memRegion ((s.sp - 3792#64) + 8#64) 256 ∗
       memRegion ((s.sp - 3792#64) + 280#64) 8 ∗
       memRegion ((s.sp - 3792#64) + 312#64) 4 ∗
       memRegion ((s.sp - 3792#64) + 320#64) 216 ∗
       memRegion ((s.sp - 3792#64) + 568#64) 3112 ∗
       F) target post hpc hrun hal x0 x1 x2 x3 x4 x5 x6 x7 ?_)
  · rw [sv];frame_perm
  intro t tp tr ta ts t5 t6 t20 t26 t28 t29 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t5 t6 t20 t26 t28 t29 ct)
  rw [memRegion_split' (b := (s.sp - 3792#64)) (N := 264) (n := 8) (k := 256)
      (b' := ((s.sp - 3792#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp - 3792#64) + 568#64)) (N := 3112) (n := 2216) (k := 896)
      (b' := ((s.sp - 3792#64) + 2784#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 3792#64) + 2784#64)) (N := 896) (n := 140) (k := 756)
      (b' := ((s.sp - 3792#64) + 2924#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 3792#64) + 2924#64)) (N := 756) (n := 140) (k := 616)
      (b' := ((s.sp - 3792#64) + 3064#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  generalize (s.sp - 3792#64) = frameStart
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion frameStart (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk16
