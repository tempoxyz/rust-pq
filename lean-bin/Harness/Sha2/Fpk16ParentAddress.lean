import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentFields
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks16
arm64_proof_prelude


namespace Path

theorem compressed (d : Args) (j i : Nat) :
    (addr d j i).compress =
      [d.layer.extractLsb' 0 8, d.tree.extractLsb' 56 8, d.tree.extractLsb' 48 8, d.tree.extractLsb' 40 8, d.tree.extractLsb' 32 8, d.tree.extractLsb' 24 8, d.tree.extractLsb' 16 8, d.tree.extractLsb' 8 8, d.tree.extractLsb' 0 8, d.typ.extractLsb' 0 8, d.kp.extractLsb' 24 8, d.kp.extractLsb' 16 8, d.kp.extractLsb' 8 8, d.kp.extractLsb' 0 8, (BitVec.ofNat 32 (j+1)).extractLsb' 24 8, (BitVec.ofNat 32 (j+1)).extractLsb' 16 8, (BitVec.ofNat 32 (j+1)).extractLsb' 8 8, (BitVec.ofNat 32 (j+1)).extractLsb' 0 8, (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 24 8, (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 16 8, (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 8 8, (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 0 8] :=
  ThashVals16.adc_eq d.layer d.tree d.typ d.kp (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (atIndex d i (j+1)))

set_option maxHeartbeats 24000000 in
theorem asBytes (s : State) (d : Args) (j i : Nat)
    (g : Good d 16) (hj : j < d.a) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216dc8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (tree : BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree) (r : Lane s d j i)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x216ec4#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (if atIndex d i j % 2 = 1 then (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) else (s.sp + BitVec.ofNat 64 (3064+16*i))) →
      t.readReg64 (.gpr 2#5) = 16#64 →
      t.readReg64 (.gpr 26#5) = (if atIndex d i j % 2 = 1 then (s.sp + BitVec.ofNat 64 (3064+16*i)) else (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j))) →
      Place t d j i → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d j ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ (addr d j i).compress) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d j ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*i)) 22 ∗ F) post := by
  rw [compressed,pts22] at next
  rw [memRegion_split' (b := (s.sp + 544#64 + BitVec.ofNat 64 (64*i))) (N := 22) (n := 1) (k := 21)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 1#64)) (N := 21) (n := 1) (k := 20)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 2#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 2#64)) (N := 20) (n := 1) (k := 19)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 3#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 3#64)) (N := 19) (n := 1) (k := 18)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 4#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 4#64)) (N := 18) (n := 1) (k := 17)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 5#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 5#64)) (N := 17) (n := 1) (k := 16)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 6#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 6#64)) (N := 16) (n := 1) (k := 15)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 7#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 7#64)) (N := 15) (n := 1) (k := 14)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 8#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 8#64)) (N := 14) (n := 1) (k := 13)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 9#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 9#64)) (N := 13) (n := 1) (k := 12)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 10#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 10#64)) (N := 12) (n := 1) (k := 11)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 11#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 11#64)) (N := 11) (n := 1) (k := 10)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 12#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 12#64)) (N := 10) (n := 1) (k := 9)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 13#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 13#64)) (N := 9) (n := 1) (k := 8)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 14#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 14#64)) (N := 8) (n := 1) (k := 7)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 15#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 15#64)) (N := 7) (n := 1) (k := 6)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 16#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 16#64)) (N := 6) (n := 1) (k := 5)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 17#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 17#64)) (N := 5) (n := 1) (k := 4)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 18#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 18#64)) (N := 4) (n := 1) (k := 3)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 19#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 19#64)) (N := 3) (n := 1) (k := 2)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 20#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 20#64)) (N := 2) (n := 1) (k := 1)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 21#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide)]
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
  refine fields s d j i z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 g hj hi F target post hpc hrun hal tree r ?_
  intro t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21
  exact next t

end Path

end Harness.Sha2.Fpk16
