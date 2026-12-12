import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.Kg24Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk24Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk24Split
import Harness.Sha2.Xpk24AddressEven
import Harness.Sha2.Xpk24AddressOdd
import Harness.Sha2.Xpk24RightHalf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

theorem descend (s : State) (q : BitVec 64) (ti j r extra : Nat) (w0 w1 w2 : BitVec 64) (len : Nat)
    (ht : ti < 2^32) (hj : j+1 < 2^32) (he : extra ≤ len) (hl : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220704#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (reg : Header s q ti j r extra w0 w1 w2)
    (next : ∀ t : State, t.pc = (if ti % 2 = 1 then 0x2205c0#64 else 0x220790#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 0#5) = (s.sp + 375#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 55#64 →
      Carry t q j r extra (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 (BitVec.ofNat 32 (ti/2)) >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 (BitVec.ofNat 32 (ti/2)) >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ (BitVec.ofNat 32 (ti/2))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 44#64) 4 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 160#64) 4 ∗ F) post := by
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine SepWP.exists_elim fun z44 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine split_index s q ti j r extra w0 w1 w2 len ht hj he hl
    z48 z56 z64 z72 z80 z88 z96 z104 z112 z128 z144 z40 z44 z160 F target post hpc hrun hal reg ?_
  intro t d48 d56 d64 d72 d80 d88 d96 d104 d112 d128 d144 d40 d44 d160 tp tr ta ts tv t0 t1 t2 tc e40 e44 e48 e56 e64 e72 e80 e88 e96 e104 e112 e128 e144 e160
  subst d48 d56 d64 d72 d80 d88 d96 d104 d112 d128 d144 d40 d44 d160
  exact next t tp tr ta ts tv t0 t1 t2 tc

theorem rightHalf (s : State) (q : BitVec 64) (j r extra : Nat)
    (h i : BitVec 32) (w0 w1 w2 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22064c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x2206a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       ((s.sp + 350#64) ↦ₛ (asBytes w0 w1 w2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       memRegion (s.sp + 350#64) 24 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 350#64)) (N := 24) (n := 2) (k := 22)
      (b' := (s.sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 352#64)) (N := 22) (n := 2) (k := 20)
      (b' := (s.sp + 354#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 354#64)) (N := 20) (n := 2) (k := 18)
      (b' := (s.sp + 356#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 356#64)) (N := 18) (n := 2) (k := 16)
      (b' := (s.sp + 358#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 358#64)) (N := 16) (n := 2) (k := 14)
      (b' := (s.sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 360#64)) (N := 14) (n := 2) (k := 12)
      (b' := (s.sp + 362#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 362#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 364#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 364#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 366#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 366#64)) (N := 8) (n := 2) (k := 6)
      (b' := (s.sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 368#64)) (N := 6) (n := 2) (k := 4)
      (b' := (s.sp + 370#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 370#64)) (N := 4) (n := 2) (k := 2)
      (b' := (s.sp + 372#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  simp only [memRegion_two, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z372 => ?_
  refine SepWP.exists_elim fun z370 => ?_
  refine SepWP.exists_elim fun z368 => ?_
  refine SepWP.exists_elim fun z366 => ?_
  refine SepWP.exists_elim fun z364 => ?_
  refine SepWP.exists_elim fun z362 => ?_
  refine SepWP.exists_elim fun z360 => ?_
  refine SepWP.exists_elim fun z358 => ?_
  refine SepWP.exists_elim fun z356 => ?_
  refine SepWP.exists_elim fun z354 => ?_
  refine SepWP.exists_elim fun z352 => ?_
  refine SepWP.exists_elim fun z350 => ?_
  refine rightHalf_raw s q j r extra h i w0 w1 w2
    z350 z352 z354 z356 z358 z360 z362 z364 z366 z368 z370 z372 F target post hpc hrun hal curr ?_
  intro t d350 d352 d354 d356 d358 d360 d362 d364 d366 d368 d370 d372 e350 e352 e354 e356 e358 e360 e362 e364 e366 e368 e370 e372
  subst d350 d352 d354 d356 d358 d360 d362 d364 d366 d368 d370 d372
  rw [nodeOdd] at next
  simp only [sepConj_assoc] at next
  exact next t

theorem addressOdd (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2205c4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x22064c#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 326#64) →
      t.readReg64 (.gpr 1#5) = q →
      t.readReg64 (.gpr 2#5) = 24#64 →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       ((s.sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       memRegion (s.sp + 304#64) 22 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 304#64)) (N := 22) (n := 1) (k := 21)
      (b' := (s.sp + 305#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 305#64)) (N := 21) (n := 1) (k := 20)
      (b' := (s.sp + 306#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 306#64)) (N := 20) (n := 1) (k := 19)
      (b' := (s.sp + 307#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 307#64)) (N := 19) (n := 1) (k := 18)
      (b' := (s.sp + 308#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 308#64)) (N := 18) (n := 1) (k := 17)
      (b' := (s.sp + 309#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 309#64)) (N := 17) (n := 1) (k := 16)
      (b' := (s.sp + 310#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 310#64)) (N := 16) (n := 1) (k := 15)
      (b' := (s.sp + 311#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 311#64)) (N := 15) (n := 1) (k := 14)
      (b' := (s.sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 312#64)) (N := 14) (n := 1) (k := 13)
      (b' := (s.sp + 313#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 313#64)) (N := 13) (n := 1) (k := 12)
      (b' := (s.sp + 314#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 314#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 316#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 316#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 318#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 318#64)) (N := 8) (n := 1) (k := 7)
      (b' := (s.sp + 319#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 319#64)) (N := 7) (n := 1) (k := 6)
      (b' := (s.sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 320#64)) (N := 6) (n := 1) (k := 5)
      (b' := (s.sp + 321#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 321#64)) (N := 5) (n := 1) (k := 4)
      (b' := (s.sp + 322#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 322#64)) (N := 4) (n := 1) (k := 3)
      (b' := (s.sp + 323#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 323#64)) (N := 3) (n := 1) (k := 2)
      (b' := (s.sp + 324#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 324#64)) (N := 2) (n := 1) (k := 1)
      (b' := (s.sp + 325#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  simp (config := {maxSteps := 1800000}) only [memRegion_two, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z325 => ?_
  refine SepWP.exists_elim fun z324 => ?_
  refine SepWP.exists_elim fun z323 => ?_
  refine SepWP.exists_elim fun z322 => ?_
  refine SepWP.exists_elim fun z321 => ?_
  refine SepWP.exists_elim fun z320 => ?_
  refine SepWP.exists_elim fun z319 => ?_
  refine SepWP.exists_elim fun z318 => ?_
  refine SepWP.exists_elim fun z316 => ?_
  refine SepWP.exists_elim fun z314 => ?_
  refine SepWP.exists_elim fun z313 => ?_
  refine SepWP.exists_elim fun z312 => ?_
  refine SepWP.exists_elim fun z311 => ?_
  refine SepWP.exists_elim fun z310 => ?_
  refine SepWP.exists_elim fun z309 => ?_
  refine SepWP.exists_elim fun z308 => ?_
  refine SepWP.exists_elim fun z307 => ?_
  refine SepWP.exists_elim fun z306 => ?_
  refine SepWP.exists_elim fun z305 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  refine addressOdd_raw s q j r extra layer tree h i w0 w1 w2
    z314 z316 z304 z305 z306 z307 z308 z309 z310 z311 z312 z313 z318 z319 z320 z321 z322 z323 z324 z325 F target post hpc hrun hal curr ?_
  intro t d314 d316 d304 d305 d306 d307 d308 d309 d310 d311 d312 d313 d318 d319 d320 d321 d322 d323 d324 d325 e304 e305 e306 e307 e308 e309 e310 e311 e312 e313 e314 e316 e318 e319 e320 e321 e322 e323 e324 e325
  subst d314 d316 d304 d305 d306 d307 d308 d309 d310 d311 d312 d313 d318 d319 d320 d321 d322 d323 d324 d325
  rw [adr_bytes] at next
  simp only [sepConj_assoc] at next
  exact next t

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem addressEven (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220794#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x220878#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 350#64) →
      t.readReg64 (.gpr 1#5) = q →
      t.readReg64 (.gpr 2#5) = 24#64 →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       ((s.sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 326#64) ↦ₛ (asBytes w0 w1 w2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       memRegion (s.sp + 304#64) 22 ∗
       memRegion (s.sp + 326#64) 24 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 304#64)) (N := 22) (n := 1) (k := 21)
      (b' := (s.sp + 305#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 305#64)) (N := 21) (n := 1) (k := 20)
      (b' := (s.sp + 306#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 306#64)) (N := 20) (n := 1) (k := 19)
      (b' := (s.sp + 307#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 307#64)) (N := 19) (n := 1) (k := 18)
      (b' := (s.sp + 308#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 308#64)) (N := 18) (n := 1) (k := 17)
      (b' := (s.sp + 309#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 309#64)) (N := 17) (n := 1) (k := 16)
      (b' := (s.sp + 310#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 310#64)) (N := 16) (n := 1) (k := 15)
      (b' := (s.sp + 311#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 311#64)) (N := 15) (n := 1) (k := 14)
      (b' := (s.sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 312#64)) (N := 14) (n := 1) (k := 13)
      (b' := (s.sp + 313#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 313#64)) (N := 13) (n := 1) (k := 12)
      (b' := (s.sp + 314#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 314#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 316#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 316#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 318#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 318#64)) (N := 8) (n := 1) (k := 7)
      (b' := (s.sp + 319#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 319#64)) (N := 7) (n := 1) (k := 6)
      (b' := (s.sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 320#64)) (N := 6) (n := 1) (k := 5)
      (b' := (s.sp + 321#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 321#64)) (N := 5) (n := 1) (k := 4)
      (b' := (s.sp + 322#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 322#64)) (N := 4) (n := 1) (k := 3)
      (b' := (s.sp + 323#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 323#64)) (N := 3) (n := 1) (k := 2)
      (b' := (s.sp + 324#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 324#64)) (N := 2) (n := 1) (k := 1)
      (b' := (s.sp + 325#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 326#64)) (N := 24) (n := 2) (k := 22)
      (b' := (s.sp + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 328#64)) (N := 22) (n := 2) (k := 20)
      (b' := (s.sp + 330#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 330#64)) (N := 20) (n := 2) (k := 18)
      (b' := (s.sp + 332#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 332#64)) (N := 18) (n := 2) (k := 16)
      (b' := (s.sp + 334#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 334#64)) (N := 16) (n := 2) (k := 14)
      (b' := (s.sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 336#64)) (N := 14) (n := 2) (k := 12)
      (b' := (s.sp + 338#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 338#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 340#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 340#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 342#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 342#64)) (N := 8) (n := 2) (k := 6)
      (b' := (s.sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 344#64)) (N := 6) (n := 2) (k := 4)
      (b' := (s.sp + 346#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 346#64)) (N := 4) (n := 2) (k := 2)
      (b' := (s.sp + 348#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  simp (config := {maxSteps := 1800000}) only [memRegion_two, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z348 => ?_
  refine SepWP.exists_elim fun z346 => ?_
  refine SepWP.exists_elim fun z344 => ?_
  refine SepWP.exists_elim fun z342 => ?_
  refine SepWP.exists_elim fun z340 => ?_
  refine SepWP.exists_elim fun z338 => ?_
  refine SepWP.exists_elim fun z336 => ?_
  refine SepWP.exists_elim fun z334 => ?_
  refine SepWP.exists_elim fun z332 => ?_
  refine SepWP.exists_elim fun z330 => ?_
  refine SepWP.exists_elim fun z328 => ?_
  refine SepWP.exists_elim fun z326 => ?_
  refine SepWP.exists_elim fun z325 => ?_
  refine SepWP.exists_elim fun z324 => ?_
  refine SepWP.exists_elim fun z323 => ?_
  refine SepWP.exists_elim fun z322 => ?_
  refine SepWP.exists_elim fun z321 => ?_
  refine SepWP.exists_elim fun z320 => ?_
  refine SepWP.exists_elim fun z319 => ?_
  refine SepWP.exists_elim fun z318 => ?_
  refine SepWP.exists_elim fun z316 => ?_
  refine SepWP.exists_elim fun z314 => ?_
  refine SepWP.exists_elim fun z313 => ?_
  refine SepWP.exists_elim fun z312 => ?_
  refine SepWP.exists_elim fun z311 => ?_
  refine SepWP.exists_elim fun z310 => ?_
  refine SepWP.exists_elim fun z309 => ?_
  refine SepWP.exists_elim fun z308 => ?_
  refine SepWP.exists_elim fun z307 => ?_
  refine SepWP.exists_elim fun z306 => ?_
  refine SepWP.exists_elim fun z305 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  refine addressEven_raw s q j r extra layer tree h i w0 w1 w2
    z314 z316 z326 z328 z330 z332 z334 z336 z338 z340 z342 z344 z346 z348 z304 z305 z306 z307 z308 z309 z310 z311 z312 z313 z318 z319 z320 z321 z322 z323 z324 z325 F target post hpc hrun hal curr ?_
  intro t d314 d316 d326 d328 d330 d332 d334 d336 d338 d340 d342 d344 d346 d348 d304 d305 d306 d307 d308 d309 d310 d311 d312 d313 d318 d319 d320 d321 d322 d323 d324 d325 e304 e305 e306 e307 e308 e309 e310 e311 e312 e313 e314 e316 e318 e319 e320 e321 e322 e323 e324 e325 e326 e328 e330 e332 e334 e336 e338 e340 e342 e344 e346 e348
  subst d314 d316 d326 d328 d330 d332 d334 d336 d338 d340 d342 d344 d346 d348 d304 d305 d306 d307 d308 d309 d310 d311 d312 d313 d318 d319 d320 d321 d322 d323 d324 d325
  rw [adr_bytes, nodeEven] at next
  simp only [sepConj_assoc] at next
  exact next t


end Harness.Sha2.Xpk24
