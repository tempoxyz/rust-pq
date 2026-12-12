import Harness.Sha2.Xpk32Code
import Harness.Shake.Xmss16Node
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Xpk32Pro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs KeccakBin.Round Harness.Sha2.Sched
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

private theorem probe (p : BitVec 64) :
    memRegion (p + 336#64) 4288 =
      (memRegion (p + 336#64) 256 ∗
       memRegion (p + 592#64) 8 ∗
       memRegion (p + 600#64) 4024) := by
  rw [memRegion_split' (b := p + 336#64) (N := 4288) (n := 256) (k := 4032) (b' := p + 592#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := p + 592#64) (N := 4032) (n := 8) (k := 4024) (b' := p + 600#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

/-- Include the probe store inside the 4288-byte block array; it is
overwritten by the zeroing call before any reads. -/
theorem enter (s : State) (out seed msgp sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2273d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp)
    (x2 : (s.readReg64 (.gpr 2#5)).truncate 32 = kp)
    (x3 : s.readReg64 (.gpr 3#5) = sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 len)
    (x5 : s.readReg64 (.gpr 5#5) = msgp)
    (x6 : s.readReg64 (.gpr 6#5) = seed)
    (x7 : s.readReg64 (.gpr 7#5) = tree)
    (next : ∀ t : State, t.pc = 0x22600c#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 4784#64) → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x227420#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp - 4784#64) + 312#64) →
      t.readReg64 (.gpr 1#5) = msgp →
      t.readReg64 (.gpr 24#5) = tree →
      t.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = sigp →
      SepWP Harness.Text.textProg target t
      ((((s.sp - 4784#64) + 16#64) ↦₆₄ out) ∗
       (((s.sp - 4784#64) + 24#64) ↦₆₄ seed) ∗
       (((s.sp - 4784#64) + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       (((s.sp - 4784#64) + 276#64) ↦₃₂ layer) ∗
       memRegion ((s.sp - 4784#64) + 336#64) 4288 ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       (s.sp ↦₃₂ layer) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 96 ∗
       memRegion ((s.sp - 4784#64) + 16#64) 8 ∗
       memRegion ((s.sp - 4784#64) + 24#64) 8 ∗
       memRegion ((s.sp - 4784#64) + 128#64) 4 ∗
       memRegion ((s.sp - 4784#64) + 276#64) 4 ∗
       memRegion ((s.sp - 4784#64) + 336#64) 4288 ∗
       (s.sp ↦₃₂ layer) ∗ F) post := by
  rw [stackFrameAt_eq_exists_pointsToWords64 s.sp 12,sepExists_sepConj_left]
  refine SepWP.exists_elim fun ws => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun hw => ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, ws = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := by
    match ws,hw with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11],_ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,rfl⟩
  rw [show s.sp - BitVec.ofNat 64 (8 * 12) = s.sp - 96#64 from rfl,
    Harness.Shake.Xmss16.saved_words, probe]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z592 => ?_
  refine SepWP.exists_elim fun z276 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (pro s out seed msgp sigp len hp layer tree kp a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a0 a1
    z16 z24 z592 z128 z276 (memRegion ((s.sp - 4784#64) + 336#64) 256 ∗
       memRegion ((s.sp - 4784#64) + 600#64) 4024 ∗ F) target post hpc hrun hal x0 x1 x2 x3 x4 x5 x6 x7 ?_)
  · frame_perm
  intro t tp tr ta ts tv tl t0 t1 t24 t21 t22 t26
  have ph := pointsTo64_entails_memRegion ((s.sp - 4784#64) + 592#64) 0#64
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (Q := (((s.sp - 4784#64) + 16#64) ↦₆₄ out) ∗
       (((s.sp - 4784#64) + 24#64) ↦₆₄ seed) ∗
       (((s.sp - 4784#64) + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       (((s.sp - 4784#64) + 276#64) ↦₃₂ layer) ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       (s.sp ↦₃₂ layer) ∗
       memRegion ((s.sp - 4784#64) + 336#64) 256 ∗
       memRegion ((s.sp - 4784#64) + 600#64) 4024 ∗ F) ph) ?_)
  · frame_perm
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts tv tl t0 t1 t24 t21 t22 t26)
  rw [probe];frame_perm

end Harness.Sha2.Xpk32
