/- Discharge the unaligned halfword loads and the two FORS address copies. -/
import Harness.Shake.Sign32Ready
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

def DecIn (sp : BitVec 64) : SepProp :=
  memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 112#64) 8 ∗
  memRegion (sp + 248#64) 32 ∗
  memRegion (sp + 280#64) 32 ∗
  memRegion (sp + 928#64) 32 ∗
  memRegion (sp + 720#64) 24

def DecOut (sp : BitVec 64) (seed : List (BitVec 8)) (t leaf hp : Nat) : SepProp :=
  ((sp + 72#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗ ((sp + 112#64) ↦₆₄ (BitVec.ofNat 64 t)) ∗
  At (sp + 248#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗ ((sp + 280#64) ↦ₛ seed) ∗ At (sp + 928#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
  memRegion (sp + 956#64) 4 ∗
  ((sp + 720#64) ↦₆₄ 0#64) ∗ ((sp + 728#64) ↦₆₄ 4#64) ∗ ((sp + 736#64) ↦₆₄ 0#64)

theorem splitDecIn (sp : BitVec 64) :
    DecIn sp = (memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 112#64) 8 ∗
  memRegion (sp + 248#64) 8 ∗
  memRegion (sp + 256#64) 8 ∗
  memRegion (sp + 264#64) 4 ∗
  memRegion (sp + 268#64) 4 ∗
  memRegion (sp + 272#64) 4 ∗
  memRegion (sp + 276#64) 4 ∗
  memRegion (sp + 280#64) 8 ∗
  memRegion (sp + 288#64) 8 ∗
  memRegion (sp + 296#64) 8 ∗
  memRegion (sp + 304#64) 8 ∗
  memRegion (sp + 928#64) 8 ∗
  memRegion (sp + 936#64) 8 ∗
  memRegion (sp + 944#64) 8 ∗
  memRegion (sp + 952#64) 8 ∗
  memRegion (sp + 720#64) 8 ∗
  memRegion (sp + 728#64) 8 ∗
  memRegion (sp + 736#64) 8) := by
  unfold DecIn
  rw [memRegion_split' (b := sp + 248#64) (N := 32) (n := 8) (k := 24) (b' := sp + 256#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 256#64) (N := 24) (n := 8) (k := 16) (b' := sp + 264#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 264#64) (N := 16) (n := 4) (k := 12) (b' := sp + 268#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 268#64) (N := 12) (n := 4) (k := 8) (b' := sp + 272#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 272#64) (N := 8) (n := 4) (k := 4) (b' := sp + 276#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 280#64) (N := 32) (n := 8) (k := 24) (b' := sp + 288#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 288#64) (N := 24) (n := 8) (k := 16) (b' := sp + 296#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 296#64) (N := 16) (n := 8) (k := 8) (b' := sp + 304#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 928#64) (N := 32) (n := 8) (k := 24) (b' := sp + 936#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 936#64) (N := 24) (n := 8) (k := 16) (b' := sp + 944#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 944#64) (N := 16) (n := 8) (k := 8) (b' := sp + 952#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 720#64) (N := 24) (n := 8) (k := 16) (b' := sp + 728#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 728#64) (N := 16) (n := 8) (k := 8) (b' := sp + 736#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem asWords (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) = ((a ↦₆₄ (Kg16.lo4 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6))) ∗ ((a + 8#64) ↦₆₄ (Kg16.lo4 (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14))) ∗ ((a + 16#64) ↦₆₄ (Kg16.lo4 (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22))) ∗ ((a + 24#64) ↦₆₄ (Kg16.lo4 (b25 ++ b24) (b27 ++ b26) (b29 ++ b28) (b31 ++ b30)))) := by
  rw [← Wots32.words4]
  simp only [Kg16.gather_hw, List.cons_append, List.nil_append]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem indices (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 32)
    (L T hp hd k : Nat) (hL : L < 2^64) (hT : T < 2^64) (hp32 : hp ≤ 32)
    (hd0 : 0 < hd) (hd64 : hd ≤ 64) (hk0 : 0 < k) (hk : k < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22fa08#64) (run : s.status = .Running) (al : s.spAligned = true)
    (hH : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 hd)
    (hT' : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 T)
    (hL' : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 L)
    (h23 : s.readReg64 (.gpr 23#5) = 0x1244682#64)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (next : ∀ (sf : State) (J : SepProp), sf.pc = 0x22fdac#64 → sf.status = .Running →
      sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (L % 2^hp) →

      KeepRegsV KC s sf →
      SepWP Harness.Text.textProg target sf
        (DecOut s.sp seed (T % 2^hd) (L % 2^hp) hp ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (DecIn s.sp ∗ (0x1244682#64 ↦ₛ seed) ∗ TypS ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := Kg32.len32 seed hseed
  rw [splitDecIn, Kg32.seed_eq]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun m736 => ?_
  refine SepWP.exists_elim fun m728 => ?_
  refine SepWP.exists_elim fun m720 => ?_
  refine SepWP.exists_elim fun m952 => ?_
  refine SepWP.exists_elim fun m944 => ?_
  refine SepWP.exists_elim fun m936 => ?_
  refine SepWP.exists_elim fun m928 => ?_
  refine SepWP.exists_elim fun m304 => ?_
  refine SepWP.exists_elim fun m296 => ?_
  refine SepWP.exists_elim fun m288 => ?_
  refine SepWP.exists_elim fun m280 => ?_
  refine SepWP.exists_elim fun m276 => ?_
  refine SepWP.exists_elim fun m272 => ?_
  refine SepWP.exists_elim fun m268 => ?_
  refine SepWP.exists_elim fun m264 => ?_
  refine SepWP.exists_elim fun m256 => ?_
  refine SepWP.exists_elim fun m248 => ?_
  refine SepWP.exists_elim fun m112 => ?_
  refine SepWP.exists_elim fun m72 => ?_
  have pad : (m276.setWidth 64).setWidth 32 = m276 := by
    apply BitVec.eq_of_toNat_eq; simp
  refine sepWP_of_pre_eq ?_
    (sdigC s (m276.setWidth 64) m72 m112 m248 m256 m280 m288 m928 m936 m944 m952 m720 m728 m736 m296 m304 m264 m268 m272
      (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) (b25 ++ b24) (b27 ++ b26) (b29 ++ b28) (b31 ++ b30) L T hp hd k hL hT hp32 hd0 hd64 hk0 hk F target post
      pc run al hH hT' hL' h23 h25 h21 ?_)
  · rw [pad]; frame_perm
  intro sf pcf runf alf spf _ r20  _ keep
  refine SepWP.weaken_pre ?_ (next sf
    (Kg32.Seed32 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) (b25 ++ b24) (b27 ++ b26) (b29 ++ b28) (b31 ++ b30) ∗ TypS ∗
      ((s.sp + 276#64) ↦₃₂ m276)) pcf runf alf spf r20  keep)
  rw [DecOut, pad, split32 (s.sp + 944#64), split32 (s.sp + 952#64), asWords]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame_apply entails_frame_left (pointsTo32_entails_memRegion (s.sp + 956#64) m276)
  exact Entails.of_eq (by simp only [At, BitVec.add_assoc, BitVec.reduceAdd]; frame_perm)

end Harness.Shake.Sign32
