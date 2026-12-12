import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk16PathStep
import Harness.Sha2.Xpk16Space
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

theorem path_loop (hms : MemsetOk) (seed tree sigp : BitVec 64)
    (layer : BitVec 32) (pk sig : List (BitVec 8)) (hl : sig.length < 2^32)
    (rr : Nat) :
    ∀ (s : State) (j ti extra : Nat) (leaf : List (BitVec 8)) (F : SepProp)
      (target : BitVec 64) (post : State → SepProp → Prop),
      560 + 16*(j+(rr+1)) ≤ sig.length → leaf.length = 16 →
      j+(rr+1) < 2^20 → ti < 2^32 → rr+1 ≤ extra → extra < 2^32 →
      s.pc = 0x219048#64 → s.status = .Running → s.spAligned = true →
      AtLevel s seed tree (sigp + BitVec.ofNat 64 (560 + 16*j)) j ti (rr+1) extra →
      (∀ t : State, t.pc = 0x219084#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
        SepWP Harness.Text.textProg target t
      (((s.sp + 164#64) ↦₃₂ layer) ∗
       memRegion (s.sp + 208#64) 28 ∗
       memRegion (s.sp + 4496#64) 16 ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 168#64) ↦ₛ (climbR pk layer tree 2#32 0#32 sig 560 j (rr+1) leaf ti).1) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F) post) →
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
  induction rr with
  | zero =>
    intro s j ti extra leaf F target post hs hn hj ht he hb hp hr ha r next
    refine level_step hms s seed tree sigp layer pk sig leaf j ti 1 extra hs hl hn
      (by omega) ht (by omega) (by omega) he hb F target post hp hr ha r ?_
    intro u upc ur ua us uv _
    rw [climbR_succ] at next
    exact next u upc ur ua us uv
  | succ rr ih =>
    intro s j ti extra leaf F target post hs hn hj ht he hb hp hr ha r next
    refine level_step hms s seed tree sigp layer pk sig leaf j ti (rr+1+1) extra hs hl hn
      (by omega) ht (by omega) (by omega) (by omega) hb F target post hp hr ha r ?_
    intro u upc ur ua us uv ru
    rw [ite_eq_right (by omega : rr+1+1 ≠ 1)] at upc
    refine Harness.Sha2.Sched.pre_eq ?_ (ih u (j+1) (ti/2) (extra-1) (up pk layer tree 2#32 0#32 j ti leaf (ProofLib.ByteSlice.slice sig (560 + 16*j) 16)) F target post
      (by omega) (up_length ..) (by omega) (by omega) (by omega) (by omega) upc ur ua ru ?_)
    · rw [us]
    intro t tp tr ta ts tv
    rw [us] at ts ⊢
    rw [climbR_succ pk layer tree 2#32 0#32 sig 560 j (rr+1)] at next
    exact next t tp tr ta ts (tv.trans uv)

theorem walk (hms : MemsetOk) (s : State) (out seed sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hp : Nat) (hs : 560+16*hp ≤ sig.length) (hl : sig.length < 2^32) (hp0 : 0 < hp) (hp20 : hp < 2^20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218f40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (x27 : s.readReg64 (.gpr 27#5) = seed)
    (next : ∀ t : State, t.pc = 0x219084#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Live s.sp out seed sigp sig.length hp layer tree kp (root pk layer tree kp sig msg hp) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗
       TreeTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Live s.sp out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗
       TreeTyp ∗ F) post := by
  have split : memRegion (s.sp + 184#64) 4344 =
      (memRegion (s.sp + 184#64) 24 ∗
       memRegion (s.sp + 208#64) 28 ∗
       memRegion (s.sp + 236#64) 4260 ∗
       memRegion (s.sp + 4496#64) 16 ∗
       memRegion (s.sp + 4512#64) 16) := by
    rw [memRegion_split' (b := (s.sp + 184#64)) (N := 4344) (n := 24) (k := 4320)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 4320) (n := 28) (k := 4292)
      (b' := (s.sp + 236#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 236#64)) (N := 4292) (n := 4260) (k := 32)
      (b' := (s.sp + 4496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4496#64)) (N := 32) (n := 16) (k := 16)
      (b' := (s.sp + 4512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (setup_path s seed sigp tree kp sig.length hp hp0 hp20 hs hl
    (((s.sp + 164#64) ↦₃₂ layer) ∗
       memRegion (s.sp + 208#64) 28 ∗
       memRegion (s.sp + 4496#64) 16 ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 168#64) ↦ₛ node pk layer tree kp sig msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ memRegion s.sp 16 ∗
       ((s.sp + 32#64) ↦₆₄ out) ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 48#64) 116 ∗
       memRegion (s.sp + 184#64) 24 ∗
       memRegion (s.sp + 236#64) 4260 ∗
       memRegion (s.sp + 4512#64) 16 ∗ F)
    target post hpc hrun hal x21 x22 x27 ?_)
  · rw [Live,split];frame_perm
  intro t tp tr ta ts tv rt
  have k0 := kp.isLt
  have put : sigp + 560#64 = (sigp + BitVec.ofNat 64 (560 + 16*0)) := rfl
  rw [put] at rt
  obtain _ | rr := hp
  · omega
  refine Harness.Sha2.Sched.pre_eq ?_ (path_loop hms seed tree sigp layer pk sig hl rr t 0 kp.toNat ((sig.length-560)/16)
    (node pk layer tree kp sig msg) (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (rr+1)) ∗
       TreeTyp ∗ memRegion s.sp 16 ∗
       ((s.sp + 32#64) ↦₆₄ out) ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 48#64) 116 ∗
       memRegion (s.sp + 184#64) 24 ∗
       memRegion (s.sp + 236#64) 4260 ∗
       memRegion (s.sp + 4512#64) 16 ∗ F)
    target post (by omega) (node_length ..) (by omega) k0 (by omega) (by omega) tp tr ta rt ?_)
  · rw [ts];frame_perm
  intro u upc ur ua us uv
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u upc ur ua us (uv.trans tv))
  rw [Live,split]; unfold root;frame_perm

end Harness.Sha2.Xpk16
