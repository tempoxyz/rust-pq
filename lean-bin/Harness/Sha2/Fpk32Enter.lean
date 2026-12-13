import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Pro
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
import Harness.Shake.Fpk24Body
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 24000000 in
theorem openLocal (sp : BitVec 64) :
    memRegion sp 5168 = memRegion sp 8 ∗
       memRegion (sp + 8#64) 16 ∗
       memRegion (sp + 24#64) 8 ∗
       memRegion (sp + 32#64) 8 ∗
       memRegion (sp + 40#64) 4 ∗
       memRegion (sp + 44#64) 4 ∗
       memRegion (sp + 48#64) 8 ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 64#64) 88 ∗
       memRegion (sp + 152#64) 8 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 168#64) 24 ∗
       memRegion (sp + 192#64) 8 ∗
       memRegion (sp + 200#64) 8 ∗
       memRegion (sp + 208#64) 40 ∗
       memRegion (sp + 248#64) 8 ∗
       memRegion (sp + 256#64) 8 ∗
       memRegion (sp + 264#64) 8 ∗
       memRegion (sp + 272#64) 800 ∗
       memRegion (sp + 1072#64) 8 ∗
       memRegion (sp + 1080#64) 4088 := by
  rw [memRegion_split' (b := sp) (N := 5168) (n := 8) (k := 5160)
      (b' := (sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 8#64)) (N := 5160) (n := 16) (k := 5144)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 5144) (n := 8) (k := 5136)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 5136) (n := 8) (k := 5128)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 5128) (n := 4) (k := 5124)
      (b' := (sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 44#64)) (N := 5124) (n := 4) (k := 5120)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 5120) (n := 8) (k := 5112)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 5112) (n := 8) (k := 5104)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 5104) (n := 88) (k := 5016)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 5016) (n := 8) (k := 5008)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 5008) (n := 8) (k := 5000)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 5000) (n := 24) (k := 4976)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 4976) (n := 8) (k := 4968)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 4968) (n := 8) (k := 4960)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 4960) (n := 40) (k := 4920)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 4920) (n := 8) (k := 4912)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 4912) (n := 8) (k := 4904)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 264#64)) (N := 4904) (n := 8) (k := 4896)
      (b' := (sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 4896) (n := 800) (k := 4096)
      (b' := (sp + 1072#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 1072#64)) (N := 4096) (n := 8) (k := 4088)
      (b' := (sp + 1080#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 50000000 in
theorem enter (s : State) (d : Args)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224dc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 d.a)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k)
    (x3 : s.readReg64 (.gpr 3#5) = d.sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 d.sig.length)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x7 : s.readReg64 (.gpr 7#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x224f18#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 5264#64) →
      t.readReg64 (.gpr 5#5) = d.mdp →
      t.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length →
      t.readReg64 (.gpr 24#5) = d.out →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp - 5264#64) 24 ∗
       (((s.sp - 5264#64) + 24#64) ↦₆₄ d.ctx) ∗
       (((s.sp - 5264#64) + 32#64) ↦₆₄ d.ap) ∗
       memRegion ((s.sp - 5264#64) + 40#64) 4 ∗
       (((s.sp - 5264#64) + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion ((s.sp - 5264#64) + 48#64) 8 ∗
       (((s.sp - 5264#64) + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion ((s.sp - 5264#64) + 64#64) 88 ∗
       (((s.sp - 5264#64) + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (((s.sp - 5264#64) + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion ((s.sp - 5264#64) + 168#64) 24 ∗
       (((s.sp - 5264#64) + 192#64) ↦₆₄ d.sigp) ∗
       (((s.sp - 5264#64) + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion ((s.sp - 5264#64) + 208#64) 40 ∗
       (((s.sp - 5264#64) + 248#64) ↦₆₄ 0#64) ∗
       (((s.sp - 5264#64) + 256#64) ↦₆₄ 4#64) ∗
       (((s.sp - 5264#64) + 264#64) ↦₆₄ 0#64) ∗
       memRegion ((s.sp - 5264#64) + 272#64) 2216 ∗
       memRegion ((s.sp - 5264#64) + 2488#64) 140 ∗
       memRegion ((s.sp - 5264#64) + 2628#64) 140 ∗
       memRegion ((s.sp - 5264#64) + 2768#64) 2400 ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 96 ∗
       memRegion (s.sp - 5264#64) 5168 ∗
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
  simp only [memRegion_eight (s.sp - 5264#64),
    memRegion_eight ((s.sp - 5264#64) + 24#64),
    memRegion_eight ((s.sp - 5264#64) + 32#64),
    memRegion_four ((s.sp - 5264#64) + 44#64),
    memRegion_eight ((s.sp - 5264#64) + 56#64),
    memRegion_eight ((s.sp - 5264#64) + 152#64),
    memRegion_eight ((s.sp - 5264#64) + 160#64),
    memRegion_eight ((s.sp - 5264#64) + 192#64),
    memRegion_eight ((s.sp - 5264#64) + 200#64),
    memRegion_eight ((s.sp - 5264#64) + 248#64),
    memRegion_eight ((s.sp - 5264#64) + 256#64),
    memRegion_eight ((s.sp - 5264#64) + 264#64),
    memRegion_eight ((s.sp - 5264#64) + 1072#64),
    sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z1072 => ?_
  refine SepWP.exists_elim fun z264 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z44 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (pro s d a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a0 a1
    z0 z24 z32 z56 z152 z160 z192 z200 z248 z256 z264 z1072 z44 g
    (memRegion ((s.sp - 5264#64) + 8#64) 16 ∗
       memRegion ((s.sp - 5264#64) + 40#64) 4 ∗
       memRegion ((s.sp - 5264#64) + 48#64) 8 ∗
       memRegion ((s.sp - 5264#64) + 64#64) 88 ∗
       memRegion ((s.sp - 5264#64) + 168#64) 24 ∗
       memRegion ((s.sp - 5264#64) + 208#64) 40 ∗
       memRegion ((s.sp - 5264#64) + 272#64) 800 ∗
       memRegion ((s.sp - 5264#64) + 1080#64) 4088 ∗
       F) target post hpc hrun hal x0 x1 x2 x3 x4 x5 x6 x7 ?_)
  · frame_perm
  intro t tp tr ta ts t5 t6 t24 t25 t28 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t5 t6 t24 t25 t28 ct)
  rw [memRegion_split' (b := (s.sp - 5264#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s.sp - 5264#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp - 5264#64) + 272#64)) (N := 2216) (n := 800) (k := 1416)
      (b' := ((s.sp - 5264#64) + 1072#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 5264#64) + 1072#64)) (N := 1416) (n := 8) (k := 1408)
      (b' := ((s.sp - 5264#64) + 1080#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 5264#64) + 1080#64)) (N := 4088) (n := 1408) (k := 2680)
      (b' := ((s.sp - 5264#64) + 2488#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 5264#64) + 2488#64)) (N := 2680) (n := 140) (k := 2540)
      (b' := ((s.sp - 5264#64) + 2628#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 5264#64) + 2628#64)) (N := 2540) (n := 140) (k := 2400)
      (b' := ((s.sp - 5264#64) + 2768#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  generalize (s.sp - 5264#64) = frameStart
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (frameStart + 1072#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion frameStart (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk32
