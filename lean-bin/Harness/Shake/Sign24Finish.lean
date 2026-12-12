/- From the first layer through all allocations and the return to the dispatcher. -/
import Harness.Shake.Sign24Done
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.SignWide

abbrev finalBytes (seed sk R fs pk : List (BitVec 8)) (t leaf hp d : Nat) :=
  R ++ fs ++ hyper seed sk hp 0 d [] pk t leaf

abbrev htCost (hp d : Nat) := d * need hp (d * xl hp)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem finish (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x21f0fc#64 WDig24.wdig24Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22eb08#64 (Xmss24.xmss24Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec)
    (s0 s : State) (outp fp : BitVec 64) (z : BitVec 32)
    (seed sk R fs pk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (hR : R.length = 24) (hfs : 24 ≤ fs.length) (hpk : pk.length = 24)
    (t leaf hp d off : Nat) (ht : t < 2^64) (hf : leaf < 2^32)
    (hh : 0 < hp) (hh9 : hp ≤ 9) (hd : 0 < d) (hd32 : d < 2^32)
    (hsize : 24 + fs.length + d * xl hp < 65536)
    (hfit : off + htCost hp d + 3*fs.length + d*xl hp + 104 ≤ 0x1000000)
    (F R0 : SepProp)
    (pc : s.pc = 0x22d590#64) (run : s.status = .Running) (frame : InFrame s0 s)
    (al : s.spAligned = true) (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs.length)
    (h24 : s.readReg64 (.gpr 24#5) = fp) (r : LayerRegs s 0) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (LInv s.sp seed sk pk [] t leaf hp d off 0 1#64 z ∗ ReturnArea s0 s.sp outp fp R fs ∗ F)
      (Done s0 outp (finalBytes seed sk R fs pk t leaf hp d) R0) := by
  unfold htCost at hfit
  cases d with
  | zero => omega
  | succ k =>
  refine htLoop hdr hmc hs hth hwd hxn hxpk seed sk hseed hsk (k+1) hp ((k+1) * xl hp) hh (by omega)
    (by unfold Xmss24.frameN; omega) hd32 _ _ k 0 s pk [] 1#64 z t leaf off 0 _ (by omega)
    ht hf hpk (Sign16.vj_empty (s.sp + 288#64) (xl hp)).1 (by rw [List.length_nil, Nat.zero_add]; exact Nat.le_refl _)
    (by omega) pc run al r ?_
  intro sf cap ptr off' w J next t' leaf' _ _ hbound pcf runf alf spf len _ keep
  have he : (hyper seed sk hp 0 (k+1) [] pk t leaf).length = (k+1) * xl hp := by
    rw [hyper_length, List.length_nil, Nat.zero_add]
  have hp' : 0 < (k+1) * xl hp := Nat.mul_pos (by omega) (by unfold xl; omega)
  refine sepWP_of_pre_eq ?_
    (leave hdr hmc s0 sf outp fp ptr cap off' R fs (hyper seed sk hp 0 (k+1) [] pk t leaf)
      hR hfs (by omega) (by omega) (by omega)
      (RestSlots s.sp ∗ LayerKeys s.sp seed sk (BitVec.ofNat 64 t') leaf' hp ∗
       ((s.sp + 312#64) ↦ₛ next) ∗ stackFrameAt (s.sp - 112#64) (10000-112) ∗
       Xmss16.TreeTyp ∗ Control s.sp w (k+1) hp ∗ J ∗ F)
      R0 pcf runf (frame.step spf keep.2.2) alf ((keep.1 23#5 (by decide)).trans h23)
      ((keep.1 24#5 (by decide)).trans h24) len)
  rw [spf, LInv, slots, stackSplit s.sp 10000 112 (by decide) (by decide)]

  frame_perm

end Harness.Shake.Sign24
