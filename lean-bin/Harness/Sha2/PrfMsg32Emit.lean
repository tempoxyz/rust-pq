import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Math
import Harness.Sha2.PrfWide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 62000000 in
set_option maxRecDepth 10000 in
theorem emit (s : State) (out : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 v32 v40 v48 v56 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224044#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (next : ∀ t : State, t.pc = 0x224168#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegsV [24#5, 25#5, 26#5, 27#5, 28#5] s t →
      ∀ (w32 w40 w48 w56 : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8),
      d0 = a0.extractLsb' 56 8 →
      d1 = a0.extractLsb' 48 8 →
      d2 = a0.extractLsb' 40 8 →
      d3 = a0.extractLsb' 32 8 →
      d4 = a0.extractLsb' 24 8 →
      d5 = a0.extractLsb' 16 8 →
      d6 = a0.extractLsb' 8 8 →
      d7 = a0.extractLsb' 0 8 →
      d8 = a1.extractLsb' 56 8 →
      d9 = a1.extractLsb' 48 8 →
      d10 = a1.extractLsb' 40 8 →
      d11 = a1.extractLsb' 32 8 →
      d12 = a1.extractLsb' 24 8 →
      d13 = a1.extractLsb' 16 8 →
      d14 = a1.extractLsb' 8 8 →
      d15 = a1.extractLsb' 0 8 →
      d16 = a2.extractLsb' 56 8 →
      d17 = a2.extractLsb' 48 8 →
      d18 = a2.extractLsb' 40 8 →
      d19 = a2.extractLsb' 32 8 →
      d20 = a2.extractLsb' 24 8 →
      d21 = a2.extractLsb' 16 8 →
      d22 = a2.extractLsb' 8 8 →
      d23 = a2.extractLsb' 0 8 →
      d24 = a3.extractLsb' 56 8 →
      d25 = a3.extractLsb' 48 8 →
      d26 = a3.extractLsb' 40 8 →
      d27 = a3.extractLsb' 32 8 →
      d28 = a3.extractLsb' 24 8 →
      d29 = a3.extractLsb' 16 8 →
      d30 = a3.extractLsb' 8 8 →
      d31 = a3.extractLsb' 0 8 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ w32) ∗
       ((s.sp + 40#64) ↦₆₄ w40) ∗
       ((s.sp + 48#64) ↦₆₄ w48) ∗
       ((s.sp + 56#64) ↦₆₄ w56) ∗
       ((s.sp + 608#64) ↦ₛ (C512.enc64 [a0, a1, a2, a3, a4, a5, a6, a7])) ∗
       (out ↦₈ d0) ∗
       ((out + 1#64) ↦₈ d1) ∗
       ((out + 2#64) ↦₈ d2) ∗
       ((out + 3#64) ↦₈ d3) ∗
       ((out + 4#64) ↦₈ d4) ∗
       ((out + 5#64) ↦₈ d5) ∗
       ((out + 6#64) ↦₈ d6) ∗
       ((out + 7#64) ↦₈ d7) ∗
       ((out + 8#64) ↦₈ d8) ∗
       ((out + 9#64) ↦₈ d9) ∗
       ((out + 10#64) ↦₈ d10) ∗
       ((out + 11#64) ↦₈ d11) ∗
       ((out + 12#64) ↦₈ d12) ∗
       ((out + 13#64) ↦₈ d13) ∗
       ((out + 14#64) ↦₈ d14) ∗
       ((out + 15#64) ↦₈ d15) ∗
       ((out + 16#64) ↦₈ d16) ∗
       ((out + 17#64) ↦₈ d17) ∗
       ((out + 18#64) ↦₈ d18) ∗
       ((out + 19#64) ↦₈ d19) ∗
       ((out + 20#64) ↦₈ d20) ∗
       ((out + 21#64) ↦₈ d21) ∗
       ((out + 22#64) ↦₈ d22) ∗
       ((out + 23#64) ↦₈ d23) ∗
       ((out + 24#64) ↦₈ d24) ∗
       ((out + 25#64) ↦₈ d25) ∗
       ((out + 26#64) ↦₈ d26) ∗
       ((out + 27#64) ↦₈ d27) ∗
       ((out + 28#64) ↦₈ d28) ∗
       ((out + 29#64) ↦₈ d29) ∗
       ((out + 30#64) ↦₈ d30) ∗
       ((out + 31#64) ↦₈ d31) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ v32) ∗
       ((s.sp + 40#64) ↦₆₄ v40) ∗
       ((s.sp + 48#64) ↦₆₄ v48) ∗
       ((s.sp + 56#64) ↦₆₄ v56) ∗
       ((s.sp + 608#64) ↦ₛ (C512.enc64 [a0, a1, a2, a3, a4, a5, a6, a7])) ∗
       memRegion out 32 ∗ F) post := by
  have hcode := prfMsg32_hasCode
  rw [memRegion_split' (b := out) (N := 32) (n := 1) (k := 31)
      (b' := (out + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := (out + 1#64)) (N := 31) (n := 1) (k := 30)
      (b' := (out + 2#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 2#64)) (N := 30) (n := 1) (k := 29)
      (b' := (out + 3#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 3#64)) (N := 29) (n := 1) (k := 28)
      (b' := (out + 4#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 4#64)) (N := 28) (n := 1) (k := 27)
      (b' := (out + 5#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 5#64)) (N := 27) (n := 1) (k := 26)
      (b' := (out + 6#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 6#64)) (N := 26) (n := 1) (k := 25)
      (b' := (out + 7#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 7#64)) (N := 25) (n := 1) (k := 24)
      (b' := (out + 8#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 8#64)) (N := 24) (n := 1) (k := 23)
      (b' := (out + 9#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 9#64)) (N := 23) (n := 1) (k := 22)
      (b' := (out + 10#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 10#64)) (N := 22) (n := 1) (k := 21)
      (b' := (out + 11#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 11#64)) (N := 21) (n := 1) (k := 20)
      (b' := (out + 12#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 12#64)) (N := 20) (n := 1) (k := 19)
      (b' := (out + 13#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 13#64)) (N := 19) (n := 1) (k := 18)
      (b' := (out + 14#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 14#64)) (N := 18) (n := 1) (k := 17)
      (b' := (out + 15#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 15#64)) (N := 17) (n := 1) (k := 16)
      (b' := (out + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 16#64)) (N := 16) (n := 1) (k := 15)
      (b' := (out + 17#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 17#64)) (N := 15) (n := 1) (k := 14)
      (b' := (out + 18#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 18#64)) (N := 14) (n := 1) (k := 13)
      (b' := (out + 19#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 19#64)) (N := 13) (n := 1) (k := 12)
      (b' := (out + 20#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 20#64)) (N := 12) (n := 1) (k := 11)
      (b' := (out + 21#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 21#64)) (N := 11) (n := 1) (k := 10)
      (b' := (out + 22#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 22#64)) (N := 10) (n := 1) (k := 9)
      (b' := (out + 23#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 23#64)) (N := 9) (n := 1) (k := 8)
      (b' := (out + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 24#64)) (N := 8) (n := 1) (k := 7)
      (b' := (out + 25#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 25#64)) (N := 7) (n := 1) (k := 6)
      (b' := (out + 26#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 26#64)) (N := 6) (n := 1) (k := 5)
      (b' := (out + 27#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 27#64)) (N := 5) (n := 1) (k := 4)
      (b' := (out + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 28#64)) (N := 4) (n := 1) (k := 3)
      (b' := (out + 29#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 29#64)) (N := 3) (n := 1) (k := 2)
      (b' := (out + 30#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 30#64)) (N := 2) (n := 1) (k := 1)
      (b' := (out + 31#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_one]
  simp only [memRegion_one,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z31 => ?_
  refine SepWP.exists_elim fun z30 => ?_
  refine SepWP.exists_elim fun z29 => ?_
  refine SepWP.exists_elim fun z28 => ?_
  refine SepWP.exists_elim fun z27 => ?_
  refine SepWP.exists_elim fun z26 => ?_
  refine SepWP.exists_elim fun z25 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z23 => ?_
  refine SepWP.exists_elim fun z22 => ?_
  refine SepWP.exists_elim fun z21 => ?_
  refine SepWP.exists_elim fun z20 => ?_
  refine SepWP.exists_elim fun z19 => ?_
  refine SepWP.exists_elim fun z18 => ?_
  refine SepWP.exists_elim fun z17 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z15 => ?_
  refine SepWP.exists_elim fun z14 => ?_
  refine SepWP.exists_elim fun z13 => ?_
  refine SepWP.exists_elim fun z12 => ?_
  refine SepWP.exists_elim fun z11 => ?_
  refine SepWP.exists_elim fun z10 => ?_
  refine SepWP.exists_elim fun z9 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z7 => ?_
  refine SepWP.exists_elim fun z6 => ?_
  refine SepWP.exists_elim fun z5 => ?_
  refine SepWP.exists_elim fun z4 => ?_
  refine SepWP.exists_elim fun z3 => ?_
  refine SepWP.exists_elim fun z2 => ?_
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  rw [C512.st8] at next ⊢
  simp only [sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 73
  refine next _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  all_goals try fin_byte


end Harness.Sha2.PrfMsg32
