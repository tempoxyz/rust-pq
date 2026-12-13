import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Last
import Harness.Sha2.Sign16Route
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy16LayerTail
import Harness.Sha2.Vfy16LayerCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

/-- Only internal layers need to recover the next public key. -/
def stepRoot (pk msg sig : List (BitVec 8)) (L d : Nat) (tree : BitVec 64) (kp : BitVec 32) (hp : Nat) :=
  if L+1<d then (Xpk16.root pk (BitVec.ofNat 32 L) tree kp sig msg hp) else msg

theorem stepRoot_length (pk msg sig : List (BitVec 8)) (L d : Nat) (tree : BitVec 64) (kp : BitVec 32) (hp : Nat) (hmsg : msg.length = 16) :
    (stepRoot pk msg sig L d tree kp hp).length = 16 := by
  unfold stepRoot;split
  · exact Xpk16.root_len ..
  · exact hmsg

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem layerRoot (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg sig : List (BitVec 8)) (L d : Nat) (tree : BitVec 64) (kp : BitVec 32) (hp : Nat) (ptr : BitVec 64)
    (hpk : pk.length = 16) (hmsg : msg.length = 16) (hs : sig.length = 560+16*hp) (hp0 : 0 < hp) (hh : hp ≤ 9) (hL : L < d) (hd : d ≤ 22)
    (off : Nat) (hf : off+1800 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214d64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (BitVec.ofNat 32 L))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x23 : s.readReg64 (.gpr 23#5) = ptr)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 sig.length)
    (next : ∀ (t : State) (off1 : Nat) (J : SepProp), off ≤ off1 → off1 ≤ off+1800 →
      t.pc = 0x214e3c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (L+1) → KeepRegsV [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       Bank s.sp pk sk ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       (ptr ↦ₛ sig) ∗
       memRegion s.sp 4 ∗
       ((s.sp + 4848#64) ↦ₛ (stepRoot pk msg sig L d tree kp hp)) ∗
       HeapAt off1 ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       Bank s.sp pk sk ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       (ptr ↦ₛ sig) ∗
       memRegion s.sp 4 ∗
       memRegion (s.sp + 4848#64) 16 ∗
       HeapAt off ∗ F) post := by
  refine pickLayer s L d hL hd (Bank s.sp pk sk ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       (ptr ↦ₛ sig) ∗
       memRegion s.sp 4 ∗
       memRegion (s.sp + 4848#64) 16 ∗
       HeapAt off ∗ F) target post hpc hrun hal x26 ?_
  intro u up ur ua us ul ku
  by_cases more : L+1<d
  · rw [ite_eq_left more] at up
    refine Harness.Sha2.Sched.pre_eq ?_ (nextRoot hms hmc u pk sk msg sig (BitVec.ofNat 32 L) tree kp hp ptr
      hpk hmsg hs hp0 hh off hf (((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗ F) target post up ur ua
      ((ku.1 26#5 (by decide)).trans x26) ((ku.1 27#5 (by decide)).trans x27) ((ku.1 21#5 (by decide)).trans x21) ((ku.1 23#5 (by decide)).trans x23) ((ku.1 28#5 (by decide)).trans x28) ?_)
    · rw [us];try frame_perm
    intro t off1 J lo hi tp tr ta ts kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t off1 J lo hi tp tr ta (ts.trans us)
      ((kt.1 20#5 (by decide)).trans ul) (ku.trans (KeepRegsV.mono (by decide) kt)))
    rw [us,stepRoot,ite_eq_left more]
    try frame_perm
  · rw [ite_eq_right more] at up
    refine Harness.Sha2.Sched.pre_eq ?_ (lastRoot u msg hmsg
      (((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       Bank s.sp pk sk ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       (ptr ↦ₛ sig) ∗
       memRegion s.sp 4 ∗
       HeapAt off ∗ F) target post up ur ua ?_)
    · rw [us];frame_perm
    intro t tp tr ta ts kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t off emp (by omega) (by omega) tp tr ta (ts.trans us)
      ((kt.1 20#5 (by decide)).trans ul) (ku.trans (KeepRegsV.mono (by decide) kt)))
    rw [us,stepRoot,ite_eq_right more,emp_sepConj];frame_perm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 21000000 in
theorem signLayer (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (L d : Nat) (tree : BitVec 64) (kp : BitVec 32) (hp : Nat) (hpk : pk.length = 16) (hsk : sk.length = 16) (hmsg : msg.length = 16)
    (hp0 : 0 < hp) (hh : hp ≤ 9) (hL : L < d) (hd : d ≤ 22)
    (lo : Nat) (hf : lo+14000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2145d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (BitVec.ofNat 32 L))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ (t : State) (ptr : BitVec 64) (off : Nat) (J : SepProp),
      lo ≤ off → off ≤ lo+14000 → t.pc = 0x214e3c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (L+1) →
      t.readReg64 (.gpr 23#5) = ptr →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((pathSig pk sk msg (BitVec.ofNat 32 L) tree kp hp).length) →
      t.readReg64 (.gpr 21#5) = tree → KeepRegsV [19#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       Bank s.sp pk sk ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion s.sp 4 ∗
       memRegion (s.sp + 560#64) 16 ∗
       memRegion (s.sp + 4864#64) 8 ∗
       memRegion (s.sp + 536#64) 24 ∗
       memRegion (s.sp + 576#64) 4272 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 4872#64) 4264 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       ((s.sp + 4848#64) ↦ₛ (stepRoot pk msg (pathSig pk sk msg (BitVec.ofNat 32 L) tree kp hp) L d tree kp hp)) ∗
       (ptr ↦ₛ (pathSig pk sk msg (BitVec.ofNat 32 L) tree kp hp)) ∗
       HeapAt off ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 4 ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (xmssPhase hms hmc s pk sk msg (BitVec.ofNat 32 L) tree kp hsk hmsg hp hp0 hh
    lo (by omega) (memRegion s.sp 4 ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗ F) target post hpc hrun hal x19 x24 x21 x26 x27 ?_)
  · frame_perm
  intro u ptr k J lo1 hi1 up ur ua us ul um ut ku
  refine Harness.Sha2.Sched.pre_eq ?_ (layerRoot hms hmc u pk sk msg (pathSig pk sk msg (BitVec.ofNat 32 L) tree kp hp) L d tree kp hp ptr
    hpk hmsg (pathLength _ _ _ _ _ _ _ hmsg) hp0 hh hL hd k (by omega)
    (memRegion (s.sp + 560#64) 16 ∗
       memRegion (s.sp + 4864#64) 8 ∗
       memRegion (s.sp + 536#64) 24 ∗
       memRegion (s.sp + 576#64) 4272 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 4872#64) 4264 ∗ J ∗ F) target post up ur ua
    ((ku.1 26#5 (by decide)).trans x26) ((ku.1 27#5 (by decide)).trans x27) ut um ul ?_)
  · rw [us,memRegion_split' (b := (s.sp + 4848#64)) (N := 24) (n := 16) (k := 8)
      (b' := (s.sp + 4864#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t off J1 lo2 hi2 tp tr ta ts tl kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ptr off (J1 ∗ J) (by omega) (by omega) tp tr ta
    (ts.trans us) tl ((kt.1 23#5 (by decide)).trans um) ((kt.1 28#5 (by decide)).trans ul)
    ((kt.1 21#5 (by decide)).trans ut)
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us];frame_perm

end Harness.Sha2.Sign16
