import Harness.Sha2.Xmss16Node
import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk16Path
import Harness.Sha2.Xpk16PathPair
import Harness.Sha2.Xpk16PathTail
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

theorem path_step (hms : MemsetOk) (s : State) (seed tree q : BitVec 64) (j ti r extra : Nat) (layer : BitVec 32)
    (pk leaf auth : List (BitVec 8)) (hl : leaf.length = 16) (ha : auth.length = 16)
    (hj : j+2 < 2^32) (ht : ti < 2^32) (hr : 0 < r) (hr32 : r < 2^32)
    (he : 0 < extra) (he32 : extra < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219048#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (reg : AtLevel s seed tree q j ti r extra)
    (next : ∀ t : State, t.pc = (if r = 1 then 0x219084#64 else 0x219048#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      AtLevel t seed tree (q+16#64) (j+1) (ti/2) (r-1) (extra-1) →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 208#64) 28 ∗
       memRegion (s.sp + 4496#64) 16 ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗
       ((s.sp + 168#64) ↦ₛ up pk layer tree 2#32 0#32 j ti leaf auth) ∗
       (q ↦ₛ auth) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 208#64) 28 ∗
       memRegion (s.sp + 4496#64) 16 ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗
       ((s.sp + 168#64) ↦ₛ leaf) ∗
       (q ↦ₛ auth) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F) post := by
  refine Xmss16.sepWP_ad28 fun z1 z0 z2 z3 z4 z5 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (step_head s seed tree q j ti r extra layer hj ht he he32
    z0 z1 z2 z3 z4 z5 (memRegion (s.sp + 4496#64) 16 ∗ ((s.sp + 168#64) ↦ₛ leaf) ∗
       (q ↦ₛ auth) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F)
    target post hpc hrun hal reg ?_)
  · frame_perm
  intro t tp tr ta ts tv t0 t2 rt
  rw [← ts] at t0 t2
  refine Harness.Sha2.Sched.pre_eq ?_ (hash_pair hms t seed tree q j ti r extra layer pk leaf auth hl ha
    (((s.sp + 164#64) ↦₃₂ layer) ∗ F) target post tp tr ta t0 t2 rt ?_)
  · rw [ts]; frame_perm
  intro u upc ur ua us uv ru
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (step_tail u seed tree q j ti r extra (up pk layer tree 2#32 0#32 j ti leaf auth) leaf
    (up_length ..) hl hj ht hr hr32 he he32
    (((s.sp + 164#64) ↦₃₂ layer) ∗
       Ad (s.sp + 208#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) ∗ (q ↦ₛ auth) ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F)
    target post upc ur ua ru ?_)
  · rw [us]; frame_perm
  intro v vp vr va vs vv rv
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono
    (Xmss16.ad_mem (s.sp + 208#64) tree layer 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)))
    (sepConj_mono_left
      (Q := ((s.sp + 164#64) ↦₃₂ layer) ∗ ((s.sp + 168#64) ↦ₛ up pk layer tree 2#32 0#32 j ti leaf auth) ∗
       (q ↦ₛ auth) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F)
      (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 4496#64)) (up_length pk layer tree 2#32 0#32 j ti leaf auth)))) ?_)
  · frame_perm
  exact next v vp vr va vs (vv.trans (uv.trans tv)) rv

theorem level_step (hms : MemsetOk) (s : State) (seed tree sigp : BitVec 64) (layer : BitVec 32) (pk sig leaf : List (BitVec 8))
    (j ti r extra : Nat) (hs : 560+16*(j+r) ≤ sig.length) (_hl : sig.length < 2^32) (hn : leaf.length = 16)
    (hj : j+2 < 2^32) (ht : ti < 2^32) (hr : 0 < r) (hr32 : r < 2^32)
    (he : 0 < extra) (he32 : extra < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219048#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (reg : AtLevel s seed tree (sigp + BitVec.ofNat 64 (560 + 16*j)) j ti r extra)
    (next : ∀ t : State, t.pc = (if r = 1 then 0x219084#64 else 0x219048#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      AtLevel t seed tree (sigp + BitVec.ofNat 64 (560 + 16*(j+1))) (j+1) (ti/2) (r-1) (extra-1) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 164#64) ↦₃₂ layer) ∗
       memRegion (s.sp + 208#64) 28 ∗
       memRegion (s.sp + 4496#64) 16 ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 168#64) ↦ₛ up pk layer tree 2#32 0#32 j ti leaf (ProofLib.ByteSlice.slice sig (560 + 16*j) 16)) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 164#64) ↦₃₂ layer) ∗
       memRegion (s.sp + 208#64) 28 ∗
       memRegion (s.sp + 4496#64) 16 ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 168#64) ↦ₛ leaf) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F) post := by
  have hsl : 560 + 16*j + 16 ≤ sig.length := by omega
  have focus := pointsToBytes_focus sigp sig (560+16*j) 16 hsl
  refine Harness.Sha2.Sched.pre_eq ?_ (path_step hms s seed tree (sigp + BitVec.ofNat 64 (560 + 16*j)) j ti r extra layer pk leaf
    (ProofLib.ByteSlice.slice sig (560 + 16*j) 16) hn (ProofLib.ByteSlice.slice_length _ _ _ hsl) hj ht hr hr32 he he32
    ((sigp ↦ₛ sig.take (560 + 16*j)) ∗
       ((sigp + BitVec.ofNat 64 ((560 + 16*j) + 16)) ↦ₛ sig.drop ((560 + 16*j) + 16)) ∗ F) target post hpc hrun hal reg ?_)
  · rw [focus];frame_perm
  intro t tp tr ta ts tv rt
  rw [Harness.Shake.Xpk16.qstep sigp j (by omega)] at rt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts tv rt)
  rw [focus];frame_perm

end Harness.Sha2.Xpk16
