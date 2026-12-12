/- Discharge the unaligned halfword loads and the two FORS address copies. -/
import Harness.Shake.Sign24Ready
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.SignWide

def DecIn (sp : BitVec 64) : SepProp :=
  memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 208#64) 32 ∗
  memRegion (sp + 240#64) 24 ∗
  memRegion (sp + 440#64) 32 ∗
  memRegion (sp + 648#64) 24

def DecOut (sp : BitVec 64) (seed : List (BitVec 8)) (t leaf hp : Nat) : SepProp :=
  ((sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((sp + 96#64) ↦₆₄ (BitVec.ofNat 64 t)) ∗
  At (sp + 208#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗ ((sp + 240#64) ↦ₛ seed) ∗ At (sp + 440#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
  memRegion (sp + 468#64) 4 ∗
  ((sp + 648#64) ↦₆₄ 0#64) ∗ ((sp + 656#64) ↦₆₄ 4#64) ∗ ((sp + 664#64) ↦₆₄ 0#64)

theorem splitDecIn (sp : BitVec 64) :
    DecIn sp = (memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 208#64) 8 ∗
  memRegion (sp + 216#64) 8 ∗
  memRegion (sp + 224#64) 4 ∗
  memRegion (sp + 228#64) 4 ∗
  memRegion (sp + 232#64) 4 ∗
  memRegion (sp + 236#64) 4 ∗
  memRegion (sp + 240#64) 8 ∗
  memRegion (sp + 248#64) 8 ∗
  memRegion (sp + 256#64) 8 ∗
  memRegion (sp + 440#64) 8 ∗
  memRegion (sp + 448#64) 8 ∗
  memRegion (sp + 456#64) 8 ∗
  memRegion (sp + 464#64) 8 ∗
  memRegion (sp + 648#64) 8 ∗
  memRegion (sp + 656#64) 8 ∗
  memRegion (sp + 664#64) 8) := by
  unfold DecIn
  rw [memRegion_split' (b := sp + 208#64) (N := 32) (n := 8) (k := 24) (b' := sp + 216#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 216#64) (N := 24) (n := 8) (k := 16) (b' := sp + 224#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 224#64) (N := 16) (n := 4) (k := 12) (b' := sp + 228#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 228#64) (N := 12) (n := 4) (k := 8) (b' := sp + 232#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 232#64) (N := 8) (n := 4) (k := 4) (b' := sp + 236#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 240#64) (N := 24) (n := 8) (k := 16) (b' := sp + 248#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 248#64) (N := 16) (n := 8) (k := 8) (b' := sp + 256#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 440#64) (N := 32) (n := 8) (k := 24) (b' := sp + 448#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 448#64) (N := 24) (n := 8) (k := 16) (b' := sp + 456#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 456#64) (N := 16) (n := 8) (k := 8) (b' := sp + 464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 648#64) (N := 24) (n := 8) (k := 16) (b' := sp + 656#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 656#64) (N := 16) (n := 8) (k := 8) (b' := sp + 664#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem asWords (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) = ((a ↦₆₄ (Kg16.lo4 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6))) ∗ ((a + 8#64) ↦₆₄ (Kg16.lo4 (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14))) ∗ ((a + 16#64) ↦₆₄ (Kg16.lo4 (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22)))) := by
  rw [← Xmss24.words3]
  simp only [Kg16.gather_hw, List.cons_append, List.nil_append]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem indices (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (L T hp hd k : Nat) (hL : L < 2^64) (hT : T < 2^64) (hp32 : hp ≤ 32)
    (hd0 : 0 < hd) (hd64 : hd ≤ 64) (hk0 : 0 < k) (hk : k < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22d198#64) (run : s.status = .Running) (al : s.spAligned = true)
    (hH : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 hd)
    (hT' : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T)
    (hL' : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 L)
    (h23 : s.readReg64 (.gpr 23#5) = 0x1244672#64)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (next : ∀ (sf : State) (J : SepProp), sf.pc = 0x22d4c0#64 → sf.status = .Running →
      sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (L % 2^hp) →
      sf.readReg64 (.gpr 22#5) = ~~~(BitVec.ofNat 64 (2^hp-1)) →
      KeepRegsV KC s sf →
      SepWP Harness.Text.textProg target sf
        (DecOut s.sp seed (T % 2^hd) (L % 2^hp) hp ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (DecIn s.sp ∗ (0x1244672#64 ↦ₛ seed) ∗ TypS ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩ := Kg24.len24 seed hseed
  rw [splitDecIn, Kg24.seed_eq]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun m664 => ?_
  refine SepWP.exists_elim fun m656 => ?_
  refine SepWP.exists_elim fun m648 => ?_
  refine SepWP.exists_elim fun m464 => ?_
  refine SepWP.exists_elim fun m456 => ?_
  refine SepWP.exists_elim fun m448 => ?_
  refine SepWP.exists_elim fun m440 => ?_
  refine SepWP.exists_elim fun m256 => ?_
  refine SepWP.exists_elim fun m248 => ?_
  refine SepWP.exists_elim fun m240 => ?_
  refine SepWP.exists_elim fun m236 => ?_
  refine SepWP.exists_elim fun m232 => ?_
  refine SepWP.exists_elim fun m228 => ?_
  refine SepWP.exists_elim fun m224 => ?_
  refine SepWP.exists_elim fun m216 => ?_
  refine SepWP.exists_elim fun m208 => ?_
  refine SepWP.exists_elim fun m96 => ?_
  refine SepWP.exists_elim fun m72 => ?_
  have pad : (m236.setWidth 64).setWidth 32 = m236 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine sepWP_of_pre_eq ?_
    (sdigC s (m236.setWidth 64) m72 m96 m208 m216 m240 m248 m440 m448 m456 m464 m648 m656 m664 m256 m224 m228 m232
      (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) L T hp hd k hL hT hp32 hd0 hd64 hk0 hk F target post
      pc run al hH hT' hL' h23 h25 h21 ?_)
  · rw [pad]; frame_perm
  intro sf pcf runf alf spf _ r20 r22 _ keep
  refine SepWP.weaken_pre ?_ (next sf
    (Kg24.Seed24 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) ∗ TypS ∗
      ((s.sp + 236#64) ↦₃₂ m236)) pcf runf alf spf r20 r22 keep)
  rw [DecOut, pad, split32 (s.sp + 456#64), split32 (s.sp + 464#64), asWords]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame_apply entails_frame_left (pointsTo32_entails_memRegion (s.sp + 468#64) m236)
  exact Entails.of_eq (by simp only [At, BitVec.add_assoc, BitVec.reduceAdd]; frame_perm)

end Harness.Shake.Sign24
