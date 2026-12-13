import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentLevels
import Harness.Sha2.Fpk16Leaves
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

/-- Forget the destination addresses only once the last gather has returned. -/
theorem freeTable (sp : BitVec 64) :
    TableAt sp 34 ⊢ memRegion (sp + 16#64) 248 ∗
       memRegion (sp + 280#64) 8 ∗
       memRegion (sp + 320#64) 8 ∗
       memRegion (sp + 336#64) 8 := by
  refine Entails.trans (Entails.of_eq (Q := ((sp + 16#64) ↦₆₄ (sp + 3592#64)) ∗
       ((sp + 24#64) ↦₆₄ (sp + 3576#64)) ∗
       ((sp + 32#64) ↦₆₄ (sp + 3560#64)) ∗
       ((sp + 40#64) ↦₆₄ (sp + 3544#64)) ∗
       ((sp + 48#64) ↦₆₄ (sp + 3528#64)) ∗
       ((sp + 56#64) ↦₆₄ (sp + 3512#64)) ∗
       ((sp + 64#64) ↦₆₄ (sp + 3608#64)) ∗
       ((sp + 72#64) ↦₆₄ (sp + 3496#64)) ∗
       ((sp + 80#64) ↦₆₄ (sp + 3480#64)) ∗
       ((sp + 88#64) ↦₆₄ (sp + 3464#64)) ∗
       ((sp + 96#64) ↦₆₄ (sp + 3448#64)) ∗
       ((sp + 104#64) ↦₆₄ (sp + 3432#64)) ∗
       ((sp + 112#64) ↦₆₄ (sp + 3416#64)) ∗
       ((sp + 120#64) ↦₆₄ (sp + 3400#64)) ∗
       ((sp + 128#64) ↦₆₄ (sp + 3384#64)) ∗
       ((sp + 136#64) ↦₆₄ (sp + 3368#64)) ∗
       ((sp + 144#64) ↦₆₄ (sp + 3352#64)) ∗
       ((sp + 152#64) ↦₆₄ (sp + 3336#64)) ∗
       ((sp + 160#64) ↦₆₄ (sp + 3320#64)) ∗
       ((sp + 168#64) ↦₆₄ (sp + 3304#64)) ∗
       ((sp + 176#64) ↦₆₄ (sp + 3288#64)) ∗
       ((sp + 184#64) ↦₆₄ (sp + 3272#64)) ∗
       ((sp + 192#64) ↦₆₄ (sp + 3256#64)) ∗
       ((sp + 200#64) ↦₆₄ (sp + 3240#64)) ∗
       ((sp + 208#64) ↦₆₄ (sp + 3224#64)) ∗
       ((sp + 216#64) ↦₆₄ (sp + 3208#64)) ∗
       ((sp + 224#64) ↦₆₄ (sp + 3192#64)) ∗
       ((sp + 232#64) ↦₆₄ (sp + 3176#64)) ∗
       ((sp + 240#64) ↦₆₄ (sp + 3160#64)) ∗
       ((sp + 248#64) ↦₆₄ (sp + 3144#64)) ∗
       ((sp + 256#64) ↦₆₄ (sp + 3128#64)) ∗
       ((sp + 280#64) ↦₆₄ (sp + 3112#64)) ∗
       ((sp + 320#64) ↦₆₄ (sp + 3096#64)) ∗
       ((sp + 336#64) ↦₆₄ (sp + 3080#64))) ?_) ?_
  · rw [table,Staged];ac_rfl
  rw [memRegion_split' (b := (sp + 16#64)) (N := 248) (n := 8) (k := 240)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 240) (n := 8) (k := 232)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 232) (n := 8) (k := 224)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 224) (n := 8) (k := 216)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 216) (n := 8) (k := 208)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 208) (n := 8) (k := 200)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 200) (n := 8) (k := 192)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 192) (n := 8) (k := 184)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 184) (n := 8) (k := 176)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 176) (n := 8) (k := 168)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 168) (n := 8) (k := 160)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 160) (n := 8) (k := 152)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 152) (n := 8) (k := 144)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 144) (n := 8) (k := 136)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 136) (n := 8) (k := 128)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 128) (n := 8) (k := 120)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 120) (n := 8) (k := 112)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 112) (n := 8) (k := 104)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 104) (n := 8) (k := 96)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 96) (n := 8) (k := 88)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 88) (n := 8) (k := 80)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 184#64)) (N := 80) (n := 8) (k := 72)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 72) (n := 8) (k := 64)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 64) (n := 8) (k := 56)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 56) (n := 8) (k := 48)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 48) (n := 8) (k := 40)
      (b' := (sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  repeat' first | apply sepConj_mono | apply pointsTo64_entails_memRegion

theorem freeLanes (sp : BitVec 64) (d : Args) (z : Nat) (g : Good d 16) :
    (sp ↦ₛ enc32 (lanes d d.a z)) ⊢ memRegion sp 140 :=
  pointsToBytes_entails_memRegion_of_length (by rw [enc32_length,length35 g])

set_option maxHeartbeats 28000000 in
theorem consume (s : State) (d : Args) (dp : BitVec 64) (g : Good d 16) :
    ((s.sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((s.sp + 376#64) ↦₆₄ 0#64) ∗
       ((s.sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((s.sp + 392#64) ↦₆₄ 0#64) ∗
       ((s.sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((s.sp + 408#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗
       ((s.sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 8 ∗
       memRegion (s.sp + 488#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 544#64) 2240 ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ tier d d.a d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d d.a 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d d.a 1)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 420#64) 4 ∗
       memRegion (s.sp + 428#64) 4 ∗
       memRegion (s.sp + 528#64) 8 ⊢
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 296#64) 16 ∗
       memRegion (s.sp + 320#64) 2744 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3064#64 + BitVec.ofNat 64 (16*d.k)) (560-16*d.k) := by
  have hk := g.km
  rw [show tier d d.a d.k = roots d d.k from rfl,show 16*(35-d.k) = 560-16*d.k by omega,
    show (s.sp + BitVec.ofNat 64 (3064+16*d.k)) = (s.sp+3064#64)+BitVec.ofNat 64 (16*d.k) by rw [BitVec.add_assoc,← BitVec.ofNat_add]]
  refine Mgf.ent1 (by sep_focus) (freeTable s.sp) ?_
  refine Mgf.ent1 (by simp only [sepConj_assoc];sep_focus) (freeLanes (s.sp+2784#64) d 0 g) ?_
  refine Mgf.ent1 (by sep_focus) (freeLanes (s.sp+2924#64) d 1 g) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 296#64) (BitVec.ofNat 64 d.a)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 304#64) (BitVec.ofNat 64 d.k)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 344#64) ((d.ctx + 64#64))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 368#64) (BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 376#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 384#64) (BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 392#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 400#64) (BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 408#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 416#64) (d.typ)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 424#64) (d.layer)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 432#64) ((((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 440#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 512#64) (0xfffffff800000000#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 520#64) (0xffffffe8fffffff0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 536#64) (d.sigp)) ?_
  rw [memRegion_split' (b := (s.sp + 296#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 320#64)) (N := 2744) (n := 8) (k := 2736)
      (b' := (s.sp + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 328#64)) (N := 2736) (n := 8) (k := 2728)
      (b' := (s.sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 336#64)) (N := 2728) (n := 8) (k := 2720)
      (b' := (s.sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 344#64)) (N := 2720) (n := 8) (k := 2712)
      (b' := (s.sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 352#64)) (N := 2712) (n := 8) (k := 2704)
      (b' := (s.sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 360#64)) (N := 2704) (n := 8) (k := 2696)
      (b' := (s.sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 368#64)) (N := 2696) (n := 8) (k := 2688)
      (b' := (s.sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 376#64)) (N := 2688) (n := 8) (k := 2680)
      (b' := (s.sp + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 384#64)) (N := 2680) (n := 8) (k := 2672)
      (b' := (s.sp + 392#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 392#64)) (N := 2672) (n := 8) (k := 2664)
      (b' := (s.sp + 400#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 400#64)) (N := 2664) (n := 8) (k := 2656)
      (b' := (s.sp + 408#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 408#64)) (N := 2656) (n := 8) (k := 2648)
      (b' := (s.sp + 416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 416#64)) (N := 2648) (n := 4) (k := 2644)
      (b' := (s.sp + 420#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 420#64)) (N := 2644) (n := 4) (k := 2640)
      (b' := (s.sp + 424#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 424#64)) (N := 2640) (n := 4) (k := 2636)
      (b' := (s.sp + 428#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 428#64)) (N := 2636) (n := 4) (k := 2632)
      (b' := (s.sp + 432#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 432#64)) (N := 2632) (n := 8) (k := 2624)
      (b' := (s.sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 440#64)) (N := 2624) (n := 8) (k := 2616)
      (b' := (s.sp + 448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 448#64)) (N := 2616) (n := 8) (k := 2608)
      (b' := (s.sp + 456#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 456#64)) (N := 2608) (n := 8) (k := 2600)
      (b' := (s.sp + 464#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 464#64)) (N := 2600) (n := 8) (k := 2592)
      (b' := (s.sp + 472#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 472#64)) (N := 2592) (n := 8) (k := 2584)
      (b' := (s.sp + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 480#64)) (N := 2584) (n := 8) (k := 2576)
      (b' := (s.sp + 488#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 488#64)) (N := 2576) (n := 8) (k := 2568)
      (b' := (s.sp + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 496#64)) (N := 2568) (n := 8) (k := 2560)
      (b' := (s.sp + 504#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 504#64)) (N := 2560) (n := 8) (k := 2552)
      (b' := (s.sp + 512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 512#64)) (N := 2552) (n := 8) (k := 2544)
      (b' := (s.sp + 520#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 520#64)) (N := 2544) (n := 8) (k := 2536)
      (b' := (s.sp + 528#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 528#64)) (N := 2536) (n := 8) (k := 2528)
      (b' := (s.sp + 536#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 536#64)) (N := 2528) (n := 8) (k := 2520)
      (b' := (s.sp + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 544#64)) (N := 2520) (n := 2240) (k := 280)
      (b' := (s.sp + 2784#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 2784#64)) (N := 280) (n := 140) (k := 140)
      (b' := (s.sp + 2924#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  exact Entails.of_eq (by simp only [Tables,sepConj_assoc];frame_perm)

end Path

end Harness.Sha2.Fpk16
