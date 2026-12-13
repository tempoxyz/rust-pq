import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentFields
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

set_option maxHeartbeats 16000000 in
theorem address (s : State) (d : Info) (h a m j : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Inner s a m j)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21bc58#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + BitVec.ofNat 64 (9456+32*j)) →
      t.readReg64 (.gpr 2#5) = 16#64 →
      Place t a m j →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d h ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 3#32 (h+1) (a+j)).compress) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d h ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*j)) 22 ∗ F) post := by
  rw [compressed,SkBlocks16.pts22] at next
  rw [memRegion_split' (b := (s.sp + 240#64 + BitVec.ofNat 64 (64*j))) (N := 22) (n := 1) (k := 21)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 1#64)) (N := 21) (n := 1) (k := 20)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 2#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 2#64)) (N := 20) (n := 1) (k := 19)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 3#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 3#64)) (N := 19) (n := 1) (k := 18)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 4#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 4#64)) (N := 18) (n := 1) (k := 17)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 5#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 5#64)) (N := 17) (n := 1) (k := 16)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 6#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 6#64)) (N := 16) (n := 1) (k := 15)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 7#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 7#64)) (N := 15) (n := 1) (k := 14)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 8#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 8#64)) (N := 14) (n := 1) (k := 13)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 9#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 9#64)) (N := 13) (n := 1) (k := 12)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 10#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 10#64)) (N := 12) (n := 1) (k := 11)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 11#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 11#64)) (N := 11) (n := 1) (k := 10)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 12#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 12#64)) (N := 10) (n := 1) (k := 9)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 13#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 13#64)) (N := 9) (n := 1) (k := 8)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 14#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 14#64)) (N := 8) (n := 1) (k := 7)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 15#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 15#64)) (N := 7) (n := 1) (k := 6)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 16#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 16#64)) (N := 6) (n := 1) (k := 5)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 17#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 17#64)) (N := 5) (n := 1) (k := 4)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 18#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 18#64)) (N := 4) (n := 1) (k := 3)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 19#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 19#64)) (N := 3) (n := 1) (k := 2)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 20#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 20#64)) (N := 2) (n := 1) (k := 1)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 21#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide)]
  simp only [sepConj_assoc,memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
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
  refine parentFields s d h a m j z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 F target post hpc hrun hal r ?_
  intro t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21
  exact next t

theorem guardIndex (s : State) (a m j : Nat) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Inner s a m j)
    (next : ∀ t : State, t.pc = 0x21bb94#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Inner t a m j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fBatch16_hasCode
  obtain ⟨x19, x20, x21, x22, x24, x25, x26, x27, x28, x29⟩ := r
  have ok : (BitVec.setWidth 32 (BitVec.ofNat 64 (a+j))).ult
      (BitVec.setWidth 32 (BitVec.ofNat 64 a)) = false := by
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not];omega
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

theorem secondChild (s : State) (a m j : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bc58#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Place s a m j)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 .lr = 0x21bc68#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + BitVec.ofNat 64 (9456+32*j+16)) →
      t.readReg64 (.gpr 2#5) = 16#64 → Place t a m j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fBatch16_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Reduce

end Harness.Sha2.FBatch16
