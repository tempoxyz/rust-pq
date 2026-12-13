import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Pro
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
import Harness.Shake.Fpk24Body
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 24000000 in
theorem openLocal (sp : BitVec 64) :
    memRegion sp 4880 = memRegion sp 24 ∗
       memRegion (sp + 24#64) 8 ∗
       memRegion (sp + 32#64) 8 ∗
       memRegion (sp + 40#64) 4 ∗
       memRegion (sp + 44#64) 4 ∗
       memRegion (sp + 48#64) 8 ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 64#64) 96 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 168#64) 8 ∗
       memRegion (sp + 176#64) 24 ∗
       memRegion (sp + 200#64) 8 ∗
       memRegion (sp + 208#64) 8 ∗
       memRegion (sp + 216#64) 24 ∗
       memRegion (sp + 240#64) 8 ∗
       memRegion (sp + 248#64) 8 ∗
       memRegion (sp + 256#64) 8 ∗
       memRegion (sp + 264#64) 520 ∗
       memRegion (sp + 784#64) 8 ∗
       memRegion (sp + 792#64) 4088 := by
  rw [memRegion_split' (b := sp) (N := 4880) (n := 24) (k := 4856)
      (b' := (sp + 24#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 4856) (n := 8) (k := 4848)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 4848) (n := 8) (k := 4840)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 4840) (n := 4) (k := 4836)
      (b' := (sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 44#64)) (N := 4836) (n := 4) (k := 4832)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 4832) (n := 8) (k := 4824)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 4824) (n := 8) (k := 4816)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 4816) (n := 96) (k := 4720)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 4720) (n := 8) (k := 4712)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 4712) (n := 8) (k := 4704)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 4704) (n := 24) (k := 4680)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 4680) (n := 8) (k := 4672)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 4672) (n := 8) (k := 4664)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 4664) (n := 24) (k := 4640)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 4640) (n := 8) (k := 4632)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 4632) (n := 8) (k := 4624)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 4624) (n := 8) (k := 4616)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 264#64)) (N := 4616) (n := 520) (k := 4096)
      (b' := (sp + 784#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 784#64)) (N := 4096) (n := 8) (k := 4088)
      (b' := (sp + 792#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 50000000 in
theorem enter (s : State) (d : Args)
    (g : Good d 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e00c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 d.a)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k)
    (x3 : s.readReg64 (.gpr 3#5) = d.sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 d.sig.length)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x7 : s.readReg64 (.gpr 7#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x21e164#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 4976#64) →
      t.readReg64 (.gpr 5#5) = d.mdp →
      t.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length →
      t.readReg64 (.gpr 24#5) = d.ctx →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp - 4976#64) 24 ∗
       (((s.sp - 4976#64) + 24#64) ↦₆₄ d.out) ∗
       (((s.sp - 4976#64) + 32#64) ↦₆₄ d.ap) ∗
       memRegion ((s.sp - 4976#64) + 40#64) 4 ∗
       (((s.sp - 4976#64) + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion ((s.sp - 4976#64) + 48#64) 8 ∗
       (((s.sp - 4976#64) + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion ((s.sp - 4976#64) + 64#64) 96 ∗
       (((s.sp - 4976#64) + 160#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (((s.sp - 4976#64) + 168#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion ((s.sp - 4976#64) + 176#64) 24 ∗
       (((s.sp - 4976#64) + 200#64) ↦₆₄ d.sigp) ∗
       (((s.sp - 4976#64) + 208#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion ((s.sp - 4976#64) + 216#64) 24 ∗
       (((s.sp - 4976#64) + 240#64) ↦₆₄ 0#64) ∗
       (((s.sp - 4976#64) + 248#64) ↦₆₄ 4#64) ∗
       (((s.sp - 4976#64) + 256#64) ↦₆₄ 0#64) ∗
       memRegion ((s.sp - 4976#64) + 264#64) 2216 ∗
       memRegion ((s.sp - 4976#64) + 2480#64) 140 ∗
       memRegion ((s.sp - 4976#64) + 2620#64) 140 ∗
       memRegion ((s.sp - 4976#64) + 2760#64) 2120 ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       (s.sp ↦₆₄ d.ap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 96 ∗
       memRegion (s.sp - 4976#64) 4880 ∗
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
  simp only [memRegion_eight ((s.sp - 4976#64) + 24#64),
    memRegion_eight ((s.sp - 4976#64) + 32#64),
    memRegion_four ((s.sp - 4976#64) + 44#64),
    memRegion_eight ((s.sp - 4976#64) + 56#64),
    memRegion_eight ((s.sp - 4976#64) + 160#64),
    memRegion_eight ((s.sp - 4976#64) + 168#64),
    memRegion_eight ((s.sp - 4976#64) + 200#64),
    memRegion_eight ((s.sp - 4976#64) + 208#64),
    memRegion_eight ((s.sp - 4976#64) + 240#64),
    memRegion_eight ((s.sp - 4976#64) + 248#64),
    memRegion_eight ((s.sp - 4976#64) + 256#64),
    memRegion_eight ((s.sp - 4976#64) + 784#64),
    sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z784 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z44 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (pro s d a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a0 a1
    z24 z32 z56 z160 z168 z200 z208 z240 z248 z256 z784 z44 g
    (memRegion (s.sp - 4976#64) 24 ∗
       memRegion ((s.sp - 4976#64) + 40#64) 4 ∗
       memRegion ((s.sp - 4976#64) + 48#64) 8 ∗
       memRegion ((s.sp - 4976#64) + 64#64) 96 ∗
       memRegion ((s.sp - 4976#64) + 176#64) 24 ∗
       memRegion ((s.sp - 4976#64) + 216#64) 24 ∗
       memRegion ((s.sp - 4976#64) + 264#64) 520 ∗
       memRegion ((s.sp - 4976#64) + 792#64) 4088 ∗
       F) target post hpc hrun hal x0 x1 x2 x3 x4 x5 x6 x7 ?_)
  · frame_perm
  intro t tp tr ta ts t5 t6 t24 t25 t28 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t5 t6 t24 t25 t28 ct)
  rw [memRegion_split' (b := ((s.sp - 4976#64) + 264#64)) (N := 2216) (n := 520) (k := 1696)
      (b' := ((s.sp - 4976#64) + 784#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 4976#64) + 784#64)) (N := 1696) (n := 8) (k := 1688)
      (b' := ((s.sp - 4976#64) + 792#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 4976#64) + 792#64)) (N := 4088) (n := 1688) (k := 2400)
      (b' := ((s.sp - 4976#64) + 2480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 4976#64) + 2480#64)) (N := 2400) (n := 140) (k := 2260)
      (b' := ((s.sp - 4976#64) + 2620#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 4976#64) + 2620#64)) (N := 2260) (n := 140) (k := 2120)
      (b' := ((s.sp - 4976#64) + 2760#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  generalize (s.sp - 4976#64) = frameStart
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (frameStart + 784#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk24
