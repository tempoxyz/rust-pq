import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk32Split
import Harness.Sha2.Xpk32AddressEven
import Harness.Sha2.Xpk32AddressOdd
import Harness.Sha2.Xpk32RightHalf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

theorem descend (s : State) (q : BitVec 64) (ti j r extra : Nat) (w0 w1 w2 w3 : BitVec 64) (_len : Nat)
    (ht : ti < 2^32) (hj : j+1 < 2^32) (he : 0 < extra) (hl : extra < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2277cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (reg : Header s q ti j r extra w0 w1 w2 w3)
    (next : ∀ t : State, t.pc = (if ti % 2 = 1 then 0x227650#64 else 0x227858#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 36#64) ↦₃₂ (be32 (BitVec.ofNat 32 (ti/2)) >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ (BitVec.ofNat 32 (ti/2))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 192#64) 4 ∗ F) post := by
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z36 => ?_
  refine split_index s q ti j r extra w0 w1 w2 w3 _len ht hj he hl
    z40 z48 z56 z64 z72 z80 z88 z96 z104 z112 z120 z128 z136 z144 z160 z176 z36 z192 F target post hpc hrun hal reg ?_
  intro t d40 d48 d56 d64 d72 d80 d88 d96 d104 d112 d120 d128 d136 d144 d160 d176 d36 d192 tp tr ta ts tv  tc e36 e40 e48 e56 e64 e72 e80 e88 e96 e104 e112 e120 e128 e136 e144 e160 e176 e192
  subst d40 d48 d56 d64 d72 d80 d88 d96 d104 d112 d120 d128 d136 d144 d160 d176 d36 d192
  exact next t tp tr ta ts tv  tc

theorem rightHalf (s : State) (q : BitVec 64) (j r extra : Nat)
    (h i : BitVec 32) (w0 w1 w2 w3 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2276e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x227768#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       ((s.sp + 390#64) ↦ₛ (asBytes w0 w1 w2 w3)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       memRegion (s.sp + 390#64) 32 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 390#64)) (N := 32) (n := 2) (k := 30)
      (b' := (s.sp + 392#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 392#64)) (N := 30) (n := 2) (k := 28)
      (b' := (s.sp + 394#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 394#64)) (N := 28) (n := 2) (k := 26)
      (b' := (s.sp + 396#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 396#64)) (N := 26) (n := 2) (k := 24)
      (b' := (s.sp + 398#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 398#64)) (N := 24) (n := 2) (k := 22)
      (b' := (s.sp + 400#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 400#64)) (N := 22) (n := 2) (k := 20)
      (b' := (s.sp + 402#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 402#64)) (N := 20) (n := 2) (k := 18)
      (b' := (s.sp + 404#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 404#64)) (N := 18) (n := 2) (k := 16)
      (b' := (s.sp + 406#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 406#64)) (N := 16) (n := 2) (k := 14)
      (b' := (s.sp + 408#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 408#64)) (N := 14) (n := 2) (k := 12)
      (b' := (s.sp + 410#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 410#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 412#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 412#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 414#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 414#64)) (N := 8) (n := 2) (k := 6)
      (b' := (s.sp + 416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 416#64)) (N := 6) (n := 2) (k := 4)
      (b' := (s.sp + 418#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 418#64)) (N := 4) (n := 2) (k := 2)
      (b' := (s.sp + 420#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  simp only [memRegion_two, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z420 => ?_
  refine SepWP.exists_elim fun z418 => ?_
  refine SepWP.exists_elim fun z416 => ?_
  refine SepWP.exists_elim fun z414 => ?_
  refine SepWP.exists_elim fun z412 => ?_
  refine SepWP.exists_elim fun z410 => ?_
  refine SepWP.exists_elim fun z408 => ?_
  refine SepWP.exists_elim fun z406 => ?_
  refine SepWP.exists_elim fun z404 => ?_
  refine SepWP.exists_elim fun z402 => ?_
  refine SepWP.exists_elim fun z400 => ?_
  refine SepWP.exists_elim fun z398 => ?_
  refine SepWP.exists_elim fun z396 => ?_
  refine SepWP.exists_elim fun z394 => ?_
  refine SepWP.exists_elim fun z392 => ?_
  refine SepWP.exists_elim fun z390 => ?_
  refine rightHalf_raw s q j r extra h i w0 w1 w2 w3
    z390 z392 z394 z396 z398 z400 z402 z404 z406 z408 z410 z412 z414 z416 z418 z420 F target post hpc hrun hal curr ?_
  intro t d390 d392 d394 d396 d398 d400 d402 d404 d406 d408 d410 d412 d414 d416 d418 d420 e390 e392 e394 e396 e398 e400 e402 e404 e406 e408 e410 e412 e414 e416 e418 e420
  subst d390 d392 d394 d396 d398 d400 d402 d404 d406 d408 d410 d412 d414 d416 d418 d420
  rw [nodeOdd] at next
  simp only [sepConj_assoc] at next
  exact next t

theorem addressOdd (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 w3 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227664#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x2276e8#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 358#64) →
      t.readReg64 (.gpr 1#5) = q →
      t.readReg64 (.gpr 2#5) = 32#64 →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       ((s.sp + 336#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       memRegion (s.sp + 336#64) 22 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 336#64)) (N := 22) (n := 1) (k := 21)
      (b' := (s.sp + 337#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 337#64)) (N := 21) (n := 1) (k := 20)
      (b' := (s.sp + 338#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 338#64)) (N := 20) (n := 1) (k := 19)
      (b' := (s.sp + 339#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 339#64)) (N := 19) (n := 1) (k := 18)
      (b' := (s.sp + 340#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 340#64)) (N := 18) (n := 1) (k := 17)
      (b' := (s.sp + 341#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 341#64)) (N := 17) (n := 1) (k := 16)
      (b' := (s.sp + 342#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 342#64)) (N := 16) (n := 1) (k := 15)
      (b' := (s.sp + 343#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 343#64)) (N := 15) (n := 1) (k := 14)
      (b' := (s.sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 344#64)) (N := 14) (n := 1) (k := 13)
      (b' := (s.sp + 345#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 345#64)) (N := 13) (n := 1) (k := 12)
      (b' := (s.sp + 346#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 346#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 348#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 348#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 350#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 350#64)) (N := 8) (n := 1) (k := 7)
      (b' := (s.sp + 351#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 351#64)) (N := 7) (n := 1) (k := 6)
      (b' := (s.sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 352#64)) (N := 6) (n := 1) (k := 5)
      (b' := (s.sp + 353#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 353#64)) (N := 5) (n := 1) (k := 4)
      (b' := (s.sp + 354#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 354#64)) (N := 4) (n := 1) (k := 3)
      (b' := (s.sp + 355#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 355#64)) (N := 3) (n := 1) (k := 2)
      (b' := (s.sp + 356#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 356#64)) (N := 2) (n := 1) (k := 1)
      (b' := (s.sp + 357#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  simp (config := {maxSteps := 1800000}) only [memRegion_two, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z357 => ?_
  refine SepWP.exists_elim fun z356 => ?_
  refine SepWP.exists_elim fun z355 => ?_
  refine SepWP.exists_elim fun z354 => ?_
  refine SepWP.exists_elim fun z353 => ?_
  refine SepWP.exists_elim fun z352 => ?_
  refine SepWP.exists_elim fun z351 => ?_
  refine SepWP.exists_elim fun z350 => ?_
  refine SepWP.exists_elim fun z348 => ?_
  refine SepWP.exists_elim fun z346 => ?_
  refine SepWP.exists_elim fun z345 => ?_
  refine SepWP.exists_elim fun z344 => ?_
  refine SepWP.exists_elim fun z343 => ?_
  refine SepWP.exists_elim fun z342 => ?_
  refine SepWP.exists_elim fun z341 => ?_
  refine SepWP.exists_elim fun z340 => ?_
  refine SepWP.exists_elim fun z339 => ?_
  refine SepWP.exists_elim fun z338 => ?_
  refine SepWP.exists_elim fun z337 => ?_
  refine SepWP.exists_elim fun z336 => ?_
  refine addressOdd_raw s q j r extra layer tree h i w0 w1 w2 w3
    z346 z348 z336 z337 z338 z339 z340 z341 z342 z343 z344 z345 z350 z351 z352 z353 z354 z355 z356 z357 F target post hpc hrun hal curr ?_
  intro t d346 d348 d336 d337 d338 d339 d340 d341 d342 d343 d344 d345 d350 d351 d352 d353 d354 d355 d356 d357 e336 e337 e338 e339 e340 e341 e342 e343 e344 e345 e346 e348 e350 e351 e352 e353 e354 e355 e356 e357
  subst d346 d348 d336 d337 d338 d339 d340 d341 d342 d343 d344 d345 d350 d351 d352 d353 d354 d355 d356 d357
  rw [adr_bytes] at next
  simp only [sepConj_assoc] at next
  exact next t

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem addressEven (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 w3 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22786c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x227970#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 390#64) →
      t.readReg64 (.gpr 1#5) = q →
      t.readReg64 (.gpr 2#5) = 32#64 →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       ((s.sp + 336#64) ↦ₛ adc layer tree 2#32 0#32 h i) ∗
       ((s.sp + 358#64) ↦ₛ (asBytes w0 w1 w2 w3)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       memRegion (s.sp + 336#64) 22 ∗
       memRegion (s.sp + 358#64) 32 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 336#64)) (N := 22) (n := 1) (k := 21)
      (b' := (s.sp + 337#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 337#64)) (N := 21) (n := 1) (k := 20)
      (b' := (s.sp + 338#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 338#64)) (N := 20) (n := 1) (k := 19)
      (b' := (s.sp + 339#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 339#64)) (N := 19) (n := 1) (k := 18)
      (b' := (s.sp + 340#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 340#64)) (N := 18) (n := 1) (k := 17)
      (b' := (s.sp + 341#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 341#64)) (N := 17) (n := 1) (k := 16)
      (b' := (s.sp + 342#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 342#64)) (N := 16) (n := 1) (k := 15)
      (b' := (s.sp + 343#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 343#64)) (N := 15) (n := 1) (k := 14)
      (b' := (s.sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 344#64)) (N := 14) (n := 1) (k := 13)
      (b' := (s.sp + 345#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 345#64)) (N := 13) (n := 1) (k := 12)
      (b' := (s.sp + 346#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 346#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 348#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 348#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 350#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 350#64)) (N := 8) (n := 1) (k := 7)
      (b' := (s.sp + 351#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 351#64)) (N := 7) (n := 1) (k := 6)
      (b' := (s.sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 352#64)) (N := 6) (n := 1) (k := 5)
      (b' := (s.sp + 353#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 353#64)) (N := 5) (n := 1) (k := 4)
      (b' := (s.sp + 354#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 354#64)) (N := 4) (n := 1) (k := 3)
      (b' := (s.sp + 355#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 355#64)) (N := 3) (n := 1) (k := 2)
      (b' := (s.sp + 356#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 356#64)) (N := 2) (n := 1) (k := 1)
      (b' := (s.sp + 357#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 358#64)) (N := 32) (n := 2) (k := 30)
      (b' := (s.sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 360#64)) (N := 30) (n := 2) (k := 28)
      (b' := (s.sp + 362#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 362#64)) (N := 28) (n := 2) (k := 26)
      (b' := (s.sp + 364#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 364#64)) (N := 26) (n := 2) (k := 24)
      (b' := (s.sp + 366#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 366#64)) (N := 24) (n := 2) (k := 22)
      (b' := (s.sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 368#64)) (N := 22) (n := 2) (k := 20)
      (b' := (s.sp + 370#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 370#64)) (N := 20) (n := 2) (k := 18)
      (b' := (s.sp + 372#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 372#64)) (N := 18) (n := 2) (k := 16)
      (b' := (s.sp + 374#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 374#64)) (N := 16) (n := 2) (k := 14)
      (b' := (s.sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 376#64)) (N := 14) (n := 2) (k := 12)
      (b' := (s.sp + 378#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 378#64)) (N := 12) (n := 2) (k := 10)
      (b' := (s.sp + 380#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 380#64)) (N := 10) (n := 2) (k := 8)
      (b' := (s.sp + 382#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 382#64)) (N := 8) (n := 2) (k := 6)
      (b' := (s.sp + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 384#64)) (N := 6) (n := 2) (k := 4)
      (b' := (s.sp + 386#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 386#64)) (N := 4) (n := 2) (k := 2)
      (b' := (s.sp + 388#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  simp (config := {maxSteps := 1800000}) only [memRegion_two, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z388 => ?_
  refine SepWP.exists_elim fun z386 => ?_
  refine SepWP.exists_elim fun z384 => ?_
  refine SepWP.exists_elim fun z382 => ?_
  refine SepWP.exists_elim fun z380 => ?_
  refine SepWP.exists_elim fun z378 => ?_
  refine SepWP.exists_elim fun z376 => ?_
  refine SepWP.exists_elim fun z374 => ?_
  refine SepWP.exists_elim fun z372 => ?_
  refine SepWP.exists_elim fun z370 => ?_
  refine SepWP.exists_elim fun z368 => ?_
  refine SepWP.exists_elim fun z366 => ?_
  refine SepWP.exists_elim fun z364 => ?_
  refine SepWP.exists_elim fun z362 => ?_
  refine SepWP.exists_elim fun z360 => ?_
  refine SepWP.exists_elim fun z358 => ?_
  refine SepWP.exists_elim fun z357 => ?_
  refine SepWP.exists_elim fun z356 => ?_
  refine SepWP.exists_elim fun z355 => ?_
  refine SepWP.exists_elim fun z354 => ?_
  refine SepWP.exists_elim fun z353 => ?_
  refine SepWP.exists_elim fun z352 => ?_
  refine SepWP.exists_elim fun z351 => ?_
  refine SepWP.exists_elim fun z350 => ?_
  refine SepWP.exists_elim fun z348 => ?_
  refine SepWP.exists_elim fun z346 => ?_
  refine SepWP.exists_elim fun z345 => ?_
  refine SepWP.exists_elim fun z344 => ?_
  refine SepWP.exists_elim fun z343 => ?_
  refine SepWP.exists_elim fun z342 => ?_
  refine SepWP.exists_elim fun z341 => ?_
  refine SepWP.exists_elim fun z340 => ?_
  refine SepWP.exists_elim fun z339 => ?_
  refine SepWP.exists_elim fun z338 => ?_
  refine SepWP.exists_elim fun z337 => ?_
  refine SepWP.exists_elim fun z336 => ?_
  refine addressEven_raw s q j r extra layer tree h i w0 w1 w2 w3
    z346 z348 z358 z360 z362 z364 z366 z368 z370 z372 z374 z376 z378 z380 z382 z384 z386 z388 z336 z337 z338 z339 z340 z341 z342 z343 z344 z345 z350 z351 z352 z353 z354 z355 z356 z357 F target post hpc hrun hal curr ?_
  intro t d346 d348 d358 d360 d362 d364 d366 d368 d370 d372 d374 d376 d378 d380 d382 d384 d386 d388 d336 d337 d338 d339 d340 d341 d342 d343 d344 d345 d350 d351 d352 d353 d354 d355 d356 d357 e336 e337 e338 e339 e340 e341 e342 e343 e344 e345 e346 e348 e350 e351 e352 e353 e354 e355 e356 e357 e358 e360 e362 e364 e366 e368 e370 e372 e374 e376 e378 e380 e382 e384 e386 e388
  subst d346 d348 d358 d360 d362 d364 d366 d368 d370 d372 d374 d376 d378 d380 d382 d384 d386 d388 d336 d337 d338 d339 d340 d341 d342 d343 d344 d345 d350 d351 d352 d353 d354 d355 d356 d357
  rw [adr_bytes, nodeEven] at next
  simp only [sepConj_assoc] at next
  exact next t


end Harness.Sha2.Xpk32
