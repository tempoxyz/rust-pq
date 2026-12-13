import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32LayerMath
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy32LayerTail
import Harness.Sha2.Vfy32LayerCall
import Harness.Shake.Sign16Layer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
def HTRegs (s : State) (x : HtState) (hp d L : Nat) (ptr : BitVec 64) : Prop :=
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 x.1.length ∧
  s.readReg64 (.gpr 28#5) = ptr ∧
  s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 x.2.2.1 ∧
  s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 L ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 x.2.2.2 ∧
  s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp ∧
  s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 d

def HTMem (sp : BitVec 64) (pk sk : List (BitVec 8)) (x : HtState)
    (hp d cap : Nat) (ptr : BitVec 64) (lo : Nat) : SepProp :=
  memRegion sp 4 ∗
       Bank sp pk sk ∗
       memRegion (sp + 616#64) 4288 ∗
       memRegion (sp + 592#64) 24 ∗
       ((sp + 528#64) ↦ₛ x.2.1) ∗
       HeapAt lo ∗
       memRegion (sp + 560#64) 8 ∗
       memRegion (sp + 568#64) 4 ∗
       memRegion (sp + 572#64) 4 ∗
       memRegion (sp + 576#64) 4 ∗
       memRegion (sp + 580#64) 4 ∗
       memRegion (sp + 584#64) 4 ∗
       ((sp + 216#64) ↦₆₄ (sp + 638#64)) ∗
       memRegion (sp + 4904#64) 24 ∗
       ((sp + 4936#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       VJ (sp + 504#64) cap ptr x.1 ∗
       ((sp + 520#64) ↦₆₄ BitVec.ofNat 64 x.1.length)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 36000000 in
theorem oneLayer (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk : List (BitVec 8)) (hpk : pk.length = 32) (hsk : sk.length = 32)
    (x : HtState) (L d hp : Nat) (hp0 : 0 < hp) (hh : hp ≤ 9) (hL : L < d) (hd : d ≤ 22)
    (bound : inBounds x hp L) (cap : Nat) (ptr : BitVec 64) (lo : Nat)
    (hv : VJg (2144+32*hp) cap x.1.length) (hf : lo+122000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x223378#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (regs : HTRegs s x hp d L ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      VJg (2144+32*hp) cap1 (hypertreeStep pk sk hp d x L).1.length →
      lo ≤ off1 → off1 ≤ lo+122000 →
      t.pc = (if L+1=d then 0x223788#64 else 0x223378#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      HTRegs t (hypertreeStep pk sk hp d x L) hp d (L+1) ptr1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (HTMem s.sp pk sk (hypertreeStep pk sk hp d x L) hp d cap1 ptr1 off1 ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (HTMem s.sp pk sk x hp d cap ptr lo ∗ F) post := by
  rcases x with ⟨data,msg,T,i⟩
  obtain ⟨hdl,hm,ht,hi⟩ := bound
  dsimp only at hdl hm ht hi hv
  have lim := sliceBound L hp (by omega) hh
  have small : i < 2^32 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨x24, x28, x21, x27, x29, x20, x23⟩ := regs
  dsimp only at x24 x21 x29
  refine Harness.Sha2.Sched.pre_eq ?_ (signLayer hms hmc s pk sk msg L d (BitVec.ofNat 64 T)
    (BitVec.ofNat 32 i) hp hpk hsk hm hp0 hh hL hd lo (by omega) (((s.sp + 4936#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       VJ (s.sp + 504#64) cap ptr data ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F)
    target post hpc hrun hal x21 (by rw [x27];bv_omega) (by rw [x29];bv_omega) x20 x23 ?_)
  · rw [HTMem];try frame_perm
  intro u src off J low high up ur ua us u19 u26 u25 u21 u20 ku
  have hsl : (pathSig pk sk msg (BitVec.ofNat 32 L) (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp).length = (2144+32*hp) := pathLength _ _ _ _ _ _ _ hm
  rw [hsl] at u25
  have rn : (stepRoot pk msg (pathSig pk sk msg (BitVec.ofNat 32 L) (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp) L d (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp).length = 32 := stepRoot_length _ _ _ _ _ _ _ _ hm
  refine Harness.Sha2.Sched.pre_eq ?_ (joinLayer hmc u ptr cap off (2144+32*hp) data src
    (pathSig pk sk msg (BitVec.ofNat 32 L) (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp) msg (stepRoot pk msg (pathSig pk sk msg (BitVec.ofNat 32 L) (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp) L d (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp) hm rn hsl L d T hp hL hd ht hh hv (by omega) (by omega)
    (((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       RoX ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗
       memRegion (s.sp + 4904#64) 24 ∗
       memRegion (s.sp + 592#64) 24 ∗
       memRegion (s.sp + 648#64) 4256 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗
       memRegion s.sp 4 ∗ J ∗ F) target post up ur ua
    u25 ((ku.1 24#5 (by decide)).trans x24) ((ku.1 28#5 (by decide)).trans x28) u26 u21 u19 ((ku.1 23#5 (by decide)).trans x23) u20 ?_)
  · rw [us,Bank,splitWork s.sp 112 (by decide)]
    frame_perm
  intro t cap1 ptr1 off1 J1 hv1 lo1 hi1 tp tr ta ts tt ti tn tl tm kt
  simp only [hypertreeStep] at next
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 (J1 ∗ J ∗ (src ↦ₛ (pathSig pk sk msg (BitVec.ofNat 32 L) (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp)))
    (by rw [List.length_append,hsl];exact hv1) (by omega) (by omega) tp tr ta (ts.trans us)
    ?_ (kt.2.2.trans ku.2.2))
  · rw [us,HTMem,Bank,splitWork s.sp 112 (by decide),memRegion_split' (b := (s.sp + 616#64)) (N := 4288) (n := 32) (k := 4256)
      (b' := (s.sp + 648#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    simp only [List.length_append,hsl];frame_perm
  · simp only [HTRegs]
    exact ⟨(by rw [List.length_append,hsl];exact tl), tm, tt, tn, ti, ((kt.1 20#5 (by decide)).trans u20), (((kt.1 23#5 (by decide)).trans (ku.1 23#5 (by decide))).trans x23)⟩

end Harness.Sha2.Sign32
