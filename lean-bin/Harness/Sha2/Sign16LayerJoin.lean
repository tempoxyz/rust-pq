import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16LayerNext
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy16LayerTail
import Harness.Sha2.Vfy16LayerCall
import Harness.Shake.Sign16Layer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
theorem joinLayer (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (cap off g : Nat) (data : List (BitVec 8)) (src : BitVec 64) (sig msg root : List (BitVec 8))
    (hmsg : msg.length = 16) (hroot : root.length = 16) (hsig : sig.length = g)
    (L d T hp : Nat) (hL : L < d) (hd : d ≤ 22) (hT : T < 2^64) (hh : hp ≤ 9)
    (hv : VJg g cap (data.length)) (hg : 8 < g) (hf : off+2*(data.length+g) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x214e3c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 g)
    (x23 : s.readReg64 (.gpr 23#5) = src)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 T)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (L+1))
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      VJg g cap1 (data.length+g) → off ≤ off1 → off1 ≤ off+2*(data.length+g) →
      t.pc = (if L+1=d then 0x214f6c#64 else 0x2145d8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (T >>> hp) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (T % 2^hp) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (L+1) →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (data.length+g) →
      t.readReg64 (.gpr 29#5) = ptr1 → KeepRegsV [19#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (VJ (s.sp + 496#64) cap1 ptr1 (data ++ sig) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 512#64) ↦₆₄ BitVec.ofNat 64 (data.length+g)) ∗
       ((s.sp + 520#64) ↦ₛ root) ∗
       memRegion (s.sp + 4848#64) 16 ∗
       (src ↦ₛ sig) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off1 ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VJ (s.sp + 496#64) cap ptr data ∗
       ((s.sp + 512#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       ((s.sp + 4848#64) ↦ₛ root) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       (src ↦ₛ sig) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (layerRoom hmc s ptr cap off g data msg root hmsg hroot
    hv hg hf (((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗ (src ↦ₛ sig) ∗ F) target post hpc hrun hal x28 ?_)
  · frame_perm
  intro u cap1 ptr1 off1 J hv1 room low high up ur ua us ul ku
  have big := hv1.2.2.2
  refine Harness.Sha2.Sched.pre_eq ?_ (copyLayer hmc u ptr1 src cap1 g data sig hsig room (by omega)
    (((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 512#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 520#64) ↦ₛ root) ∗
       ((s.sp + 4848#64) ↦ₛ root) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off1 ∗
       J ∗ F) target post up ur ua ul ((ku.1 23#5 (by decide)).trans x23) ((ku.1 28#5 (by decide)).trans x28) ?_)
  · rw [us];frame_perm
  intro v vp vr va vs vl vg vm kv
  refine Harness.Sha2.Sched.pre_eq ?_ (advanceLayer v data.length g L d T hp hL hd hT hh
    (VJ (s.sp + 496#64) cap1 ptr1 (data ++ sig) ∗
       ((s.sp + 520#64) ↦ₛ root) ∗
       ((s.sp + 4848#64) ↦ₛ root) ∗
       (src ↦ₛ sig) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off1 ∗
       J ∗ F) target post vp vr va (((kv.1 21#5 (by decide)).trans (ku.1 21#5 (by decide))).trans x21) (((kv.1 20#5 (by decide)).trans (ku.1 20#5 (by decide))).trans x20) vl vg ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts tt ti tn tl kt
  refine SepWP.weaken_pre ?_ (next t cap1 ptr1 off1 J hv1 low high tp tr ta (ts.trans (vs.trans us))
    tt ti tn tl ((kt.1 29#5 (by decide)).trans vm) (((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kv)).trans (KeepRegsV.mono (by decide) kt)))
  rw [vs,us]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 4848#64)) hroot) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign16
