import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Columns
import Harness.Sha2.PrfMsg16Mix
import Harness.Sha2.PrfMsg16Swap
import Harness.Sha2.PrfMsg16IRun
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 7000 in
theorem assemble (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2155bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = (s.sp + 240#64))
    (x20 : s.readReg64 (.gpr 20#5) = 16#64)
    (next : ∀ t : State, t.pc = 0x215704#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = BitVec.zeroExtend 64 b5 →
      t.readReg64 (.gpr 1#5) = BitVec.zeroExtend 64 b4 →
      t.readReg64 (.gpr 2#5) = BitVec.zeroExtend 64 b3 →
      t.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 b2 →
      t.readReg64 (.gpr 4#5) = BitVec.zeroExtend 64 b1 →
      t.readReg64 (.gpr 10#5) = BitVec.zeroExtend 64 b13 →
      t.readReg64 (.gpr 11#5) = BitVec.zeroExtend 64 b12 →
      t.readReg64 (.gpr 12#5) = BitVec.zeroExtend 64 b11 →
      t.readReg64 (.gpr 13#5) = BitVec.zeroExtend 64 b10 →
      t.readReg64 (.gpr 14#5) = BitVec.zeroExtend 64 b9 →
      t.readReg64 (.gpr 15#5) = BitVec.zeroExtend 64 b0 →
      t.readReg64 (.gpr 16#5) = BitVec.zeroExtend 64 b8 →
      t.readReg64 (.gpr 17#5) = BitVec.zeroExtend 64 b7 →
      t.readReg64 (.gpr 18#5) = BitVec.zeroExtend 64 b6 →
      t.readReg64 (.gpr 5#5) = 48#64 →
      t.readReg64 (.gpr 22#5) = (s.sp + 240#64) →
      t.readReg64 (.gpr 20#5) = 16#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       ((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       cellsO (s.sp + 176#64) 0 (arr (Spec.SHA256.blockWords (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 0) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ShiftTables ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 44#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗ F) post := by
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z44 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (keyWords s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z64 z72
    (((s.sp + 40#64) ↦₃₂ z40) ∗
       ((s.sp + 44#64) ↦₃₂ z44) ∗
       ((s.sp + 176#64) ↦₆₄ z176) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗
       ((s.sp + 192#64) ↦₆₄ z192) ∗
       ((s.sp + 200#64) ↦₆₄ z200) ∗
       ((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗
       ((s.sp + 232#64) ↦₆₄ z232) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗ F) target post hpc hrun hal ?_)
  · frame_perm
  intro a ap ar aa sa a15 a16 a8 a5 q5 q6 ka
  refine Harness.Sha2.Sched.pre_eq ?_ (columns a b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z40 z44
    (((s.sp + 176#64) ↦₆₄ z176) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗
       ((s.sp + 192#64) ↦₆₄ z192) ∗
       ((s.sp + 200#64) ↦₆₄ z200) ∗
       ((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗
       ((s.sp + 232#64) ↦₆₄ z232) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗ F) target post ap ar aa a15 a16 a8 a5 q5 q6 ?_)
  · rw [sa]
  intro c cp cr ca sc c0 c1 c2 c3 c4 c10 c11 c12 c13 c14 c15 c16 c17 c18 kc v0 v1 v2 v3 v5 v6
  rw [sa] at sc ⊢
  refine mix c _ _ _ _ _ target post cp cr ca v0 v1 v2 v3 v5 v6 ?_
  intro m mp mr ma sm km vm
  have hmix : m.readVReg128 0#5 = ((b15 ^^^ 54#8) ++ (b14 ^^^ 54#8) ++ (b13 ^^^ 54#8) ++ (b12 ^^^ 54#8) ++ (b11 ^^^ 54#8) ++ (b10 ^^^ 54#8) ++ (b9 ^^^ 54#8) ++ (b8 ^^^ 54#8)) ++ ((b7 ^^^ 54#8) ++ (b6 ^^^ 54#8) ++ (b5 ^^^ 54#8) ++ (b4 ^^^ 54#8) ++ (b3 ^^^ 54#8) ++ (b2 ^^^ 54#8) ++ (b1 ^^^ 54#8) ++ (b0 ^^^ 54#8)) := by
    exact vm.trans (laneMix (b0 ^^^ 0x36#8) (b1 ^^^ 0x36#8) (b2 ^^^ 0x36#8) (b3 ^^^ 0x36#8) (b4 ^^^ 0x36#8) (b5 ^^^ 0x36#8) (b6 ^^^ 0x36#8) (b7 ^^^ 0x36#8) (b8 ^^^ 0x36#8) (b9 ^^^ 0x36#8) (b10 ^^^ 0x36#8) (b11 ^^^ 0x36#8) (b12 ^^^ 0x36#8) (b13 ^^^ 0x36#8) (b14 ^^^ 0x36#8) (b15 ^^^ 0x36#8))
  rw [sc] at sm
  refine Harness.Sha2.Sched.pre_eq ?_ (swap m (b0 ^^^ 0x36#8) (b1 ^^^ 0x36#8) (b2 ^^^ 0x36#8) (b3 ^^^ 0x36#8) (b4 ^^^ 0x36#8) (b5 ^^^ 0x36#8) (b6 ^^^ 0x36#8) (b7 ^^^ 0x36#8) (b8 ^^^ 0x36#8) (b9 ^^^ 0x36#8) (b10 ^^^ 0x36#8) (b11 ^^^ 0x36#8) (b12 ^^^ 0x36#8) (b13 ^^^ 0x36#8) (b14 ^^^ 0x36#8) (b15 ^^^ 0x36#8) z176 z184 z192 z200 z208 z216 z224 z232
    ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       ((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗ F) target post mp mr ma hmix ?_)
  · rw [sm];frame_perm
  intro t tp tr ta ts kw w176 w184 w192 w200 w208 w216 w224 w232 r176 r184 r192 r200 r208 r216 r224 r232
  rw [sm] at ts ⊢
  have kt := km.trans kw
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts
        ((kt.1 0#5 (by decide)).trans c0)
    ((kt.1 1#5 (by decide)).trans c1)
    ((kt.1 2#5 (by decide)).trans c2)
    ((kt.1 3#5 (by decide)).trans c3)
    ((kt.1 4#5 (by decide)).trans c4)
    ((kt.1 10#5 (by decide)).trans c10)
    ((kt.1 11#5 (by decide)).trans c11)
    ((kt.1 12#5 (by decide)).trans c12)
    ((kt.1 13#5 (by decide)).trans c13)
    ((kt.1 14#5 (by decide)).trans c14)
    ((kt.1 15#5 (by decide)).trans c15)
    ((kt.1 16#5 (by decide)).trans c16)
    ((kt.1 17#5 (by decide)).trans c17)
    ((kt.1 18#5 (by decide)).trans c18)
    ((kt.1 5#5 (by decide)).trans ((kc.1 5#5 (by decide)).trans a5))
    ((kt.1 22#5 (by decide)).trans ((kc.1 22#5 (by decide)).trans ((ka.1 22#5 (by decide)).trans x22)))
    ((kt.1 20#5 (by decide)).trans ((kc.1 20#5 (by decide)).trans ((ka.1 20#5 (by decide)).trans x20)))
    (kt.2.2.trans (kc.2.2.trans ka.2.2)))
  rw [show mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = [(b0 ^^^ 0x36#8), (b1 ^^^ 0x36#8), (b2 ^^^ 0x36#8), (b3 ^^^ 0x36#8), (b4 ^^^ 0x36#8), (b5 ^^^ 0x36#8), (b6 ^^^ 0x36#8), (b7 ^^^ 0x36#8), (b8 ^^^ 0x36#8), (b9 ^^^ 0x36#8), (b10 ^^^ 0x36#8), (b11 ^^^ 0x36#8), (b12 ^^^ 0x36#8), (b13 ^^^ 0x36#8), (b14 ^^^ 0x36#8), (b15 ^^^ 0x36#8), 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] by rfl,HMsg16.asWords,r176, r184, r192, r200, r208, r216, r224, r232]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  frame_perm

end Harness.Sha2.PrfMsg16
