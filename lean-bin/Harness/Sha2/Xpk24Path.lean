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
import Harness.Sha2.Xpk24Marshal
import Harness.Sha2.Xpk24Ascend
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

def LoopInv (s : State) (sigp : BitVec 64) (_sig : List (BitVec 8))
    (j ti r : Nat) (leaf : List (BitVec 8)) : Prop :=
  ∃ w0 w1 w2 : BitVec 64, leaf = (asBytes w0 w1 w2) ∧
    Header s (sigp + BitVec.ofNat 64 (1224 + 24*j)) ti j r (1224+24*(j+1)) w0 w1 w2

theorem delivered {s : State} {sigp : BitVec 64} {sig leaf : List (BitVec 8)}
    {j ti r : Nat} (current : LoopInv s sigp sig j ti r (leaf)) : Result s leaf := by
  obtain ⟨w0, w1, w2,e,hd⟩ := current
  obtain ⟨x9, x12, x13, x19, x21, x22, x24, x25⟩ := hd
  exact ⟨w0, w1, w2,e,⟨x21, x13, x12⟩⟩

theorem path_step (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (sigp seed : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (pk sig leaf : List (BitVec 8)) (j ti r : Nat)
    (hs : 1224+24*(j+r) ≤ sig.length) (hl : sig.length < 2^32) (ht : ti < 2^32) (hj : j+2 < 2^32) (hr : 0 < r) (hr32 : r < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220704#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (reg : LoopInv s sigp sig j ti r (leaf))
    (next : ∀ t : State, t.pc = (if r = 1 then 0x22087c#64 else 0x220704#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      LoopInv t sigp sig (j+1) (ti/2) (r-1) (up pk layer tree 2#32 0#32 j ti leaf (ProofLib.ByteSlice.slice sig (1224 + 24*j) 24)) →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 40#64) 4 ∗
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
       memRegion (s.sp + 160#64) 4 ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       memRegion (s.sp + 304#64) 128 ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (sigp ↦ₛ sig) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 40#64) 4 ∗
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
       memRegion (s.sp + 160#64) 4 ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       memRegion (s.sp + 304#64) 128 ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (sigp ↦ₛ sig) ∗ F) post := by
  have hsl : 1224+24*j+24 ≤ sig.length := by omega
  have focus := pointsToBytes_focus sigp sig (1224 + 24*j) 24 hsl
  obtain ⟨w0, w1, w2,rfl,hregs⟩ := reg
  refine Harness.Sha2.Sched.pre_eq ?_ (ascend hmc hms s (sigp + BitVec.ofNat 64 (1224 + 24*j)) ti j r (1224+24*(j+1)) w0 w1 w2 sig.length
    layer tree seed pk (ProofLib.ByteSlice.slice sig (1224 + 24*j) 24) (ProofLib.ByteSlice.slice_length _ _ _ hsl)
    ht hj hr hr32 (by omega) (by omega) ((sigp ↦ₛ sig.take (1224 + 24*j)) ∗
       ((sigp + BitVec.ofNat 64 ((1224 + 24*j) + 24)) ↦ₛ sig.drop ((1224 + 24*j) + 24)) ∗ F)
    target post hpc hrun hal hregs ?_)
  · rw [focus];frame_perm
  intro u upc ur ua us uv nu
  refine Harness.Sha2.Sched.pre_eq ?_ (next u upc ur ua us uv ?_)
  · rw [focus];frame_perm
  have a : sigp + BitVec.ofNat 64 (1224 + 24*j) + 24#64 = sigp + BitVec.ofNat 64 (1224 + 24*(j+1)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have b : (1224 + 24*((j+1)+1)) = (1224+24*(j+1))+24 := by omega
  unfold Next at nu
  unfold LoopInv
  rw [a] at nu
  rw [b]
  exact nu

theorem path_loop (hmc : MemcpyOk) (hms : MemsetOk) (seed tree sigp : BitVec 64)
    (layer : BitVec 32) (pk sig : List (BitVec 8)) (hl : sig.length < 2^32) (rr : Nat) :
    ∀ (s : State) (j ti : Nat) (leaf : List (BitVec 8)) (F : SepProp)
      (target : BitVec 64) (post : State → SepProp → Prop),
      1224 + 24*(j+(rr+1)) ≤ sig.length → j+(rr+1) < 2^20 → ti < 2^32 →
      s.pc = 0x220704#64 → s.status = .Running → s.spAligned = true →
      LoopInv s sigp sig j ti (rr+1) (leaf) →
      (∀ t : State, t.pc = 0x22087c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s → Result t ((climbR pk layer tree 2#32 0#32 sig 1224 j (rr+1) leaf ti).1) →
        SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 40#64) 4 ∗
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
       memRegion (s.sp + 160#64) 4 ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       memRegion (s.sp + 304#64) 128 ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (sigp ↦ₛ sig) ∗ F) post) →
      SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 40#64) 4 ∗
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
       memRegion (s.sp + 160#64) 4 ∗
       ((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       memRegion (s.sp + 304#64) 128 ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (sigp ↦ₛ sig) ∗ F) post := by
  induction rr with
  | zero =>
    intro s j ti leaf F target post hs hj ht hp hr ha r next
    refine path_step hmc hms s sigp seed layer tree pk sig leaf j ti 1 hs hl ht
      (by omega) (by decide) (by decide) F target post hp hr ha r ?_
    intro u upc ur ua us uv recd
    rw [climbR_succ] at next
    exact next u upc ur ua us uv (delivered recd)
  | succ rr ih =>
    intro s j ti leaf F target post hs hj ht hp hr ha r next
    refine path_step hmc hms s sigp seed layer tree pk sig leaf j ti (rr+1+1) hs hl ht
      (by omega) (by omega) (by omega) F target post hp hr ha r ?_
    intro u upc ur ua us uv ru
    rw [ite_eq_right (by omega : rr+1+1 ≠ 1)] at upc
    refine Harness.Sha2.Sched.pre_eq ?_ (ih u (j+1) (ti/2) (up pk layer tree 2#32 0#32 j ti leaf (ProofLib.ByteSlice.slice sig (1224 + 24*j) 24)) F target post
      (by omega) (by omega) (by omega) upc ur ua ru ?_)
    · rw [us]
    intro t tp tr ta ts tv rt
    rw [us] at ts ⊢
    rw [climbR_succ pk layer tree 2#32 0#32 sig 1224 j (rr+1)] at next
    exact next t tp tr ta ts (tv.trans uv) rt

end Harness.Sha2.Xpk24
