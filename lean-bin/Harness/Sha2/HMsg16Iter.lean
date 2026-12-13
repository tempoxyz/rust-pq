import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16HashBlock
import Harness.Sha2.HMsg16Extend
import Harness.Sha2.HMsg16Branch
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem iteration (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (vec seedp ptr : BitVec 64) (seed : List (BitVec 8)) (m i off : Nat)
    (hs : seed.length = 64) (hi : i ≤ 1) (hm : m ≤ 64) (hf : off+2240 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216398#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = vec)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x21 : s.readReg64 (.gpr 21#5) = seedp)
    (x22 : s.readReg64 (.gpr 22#5) = 64#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (32*i))
    (_x24 : s.readReg64 (.gpr 24#5) = ptr)
    (x25 : s.readReg64 (.gpr 25#5) = 0x200290#64)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (x28 : s.readReg64 (.gpr 28#5) = 1#64)
    (next : ∀ (t : State) (dst : BitVec 64) (endOff : Nat), t.pc = (if 32*(i+1) < m then 0x216398#64 else 0x216498#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = vec →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 21#5) = seedp →
      t.readReg64 (.gpr 22#5) = 64#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (32*(i+1)) →
      t.readReg64 (.gpr 24#5) = dst →
      t.readReg64 (.gpr 25#5) = 0x200290#64 →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 ((i+1)) →
      t.readReg64 (.gpr 28#5) = 1#64 →
      off ≤ endOff → endOff ≤ off+1280 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*(i+1))) ∗
       ((s.sp + 448#64) ↦₆₄ dst) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*(i+1))) ∗
       (dst ↦ₛ stream seed (i+1)) ∗
       (seedp ↦ₛ seed) ∗
       memRegion (s.sp + 144#64) 24 ∗
       memRegion (s.sp + 176#64) 32 ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       HeapAt endOff ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
       ((s.sp + 448#64) ↦₆₄ ptr) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
       (ptr ↦ₛ stream seed i) ∗
       (seedp ↦ₛ seed) ∗
       memRegion (s.sp + 144#64) 24 ∗
       memRegion (s.sp + 176#64) 32 ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (hashBlock s hms hmc seedp seed i off hs hi hf
    (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
       ((s.sp + 448#64) ↦₆₄ ptr) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
       (ptr ↦ₛ stream seed i) ∗
     F) target post hpc hrun hal x21 x22 x28 x25 x27 ?_)
  · frame_perm
  intro u lo up ur ua us lo0 lo1 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (extendT u hmc ptr seed i lo hi (by omega)
    (memRegion (s.sp + 144#64) 24 ∗
     (seedp ↦ₛ seed) ∗
     SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
     stackFrameAt (s.sp - 112#64) 608 ∗
     anyHeap ∗
     F)
    target post up ur ua ((ku.1 23#5 (by decide)).trans x23) ?_)
  · rw [us,show stackFrameAt s.sp 720 = _ from stackFrameAt_split s.sp 112 608];frame_perm
  intro v vp vr va vs v23 v24 kv
  have vsp := vs.trans us
  have k := (KeepRegsV.mono (rs' := [19#5, 20#5, 21#5, 22#5, 25#5, 27#5, 28#5]) (by decide) ku).trans kv
  rw [← vs]
  refine Mgf.pf (by sep_focus) (again v m i hi hm _ target post vp vr va
    ((k.1 20#5 (by decide)).trans x20) v23 ((k.1 27#5 (by decide)).trans x27) ?_)
  intro t tp tr ta ts t23 t27 kt
  have km := (KeepRegsV.mono (rs' := [19#5, 20#5, 21#5, 22#5, 25#5, 28#5]) (by decide) k).trans (KeepRegsV.mono (rs' := [19#5, 20#5, 21#5, 22#5, 25#5, 28#5]) (by decide) kt)
  refine SepWP.weaken_pre ?_ (next t (newPtr1 lo) (lo+32*(i+1)) tp tr ta (ts.trans vsp)
    ((km.1 19#5 (by decide)).trans x19) ((km.1 20#5 (by decide)).trans x20) ((km.1 21#5 (by decide)).trans x21) ((km.1 22#5 (by decide)).trans x22) t23 ((kt.1 24#5 (by decide)).trans v24) ((km.1 25#5 (by decide)).trans x25) t27 ((km.1 28#5 (by decide)).trans x28)
    (by omega) (by omega) km.2.2)
  rw [vsp,show stackFrameAt s.sp 720 = _ from stackFrameAt_split s.sp 112 608]
  refine Mgf.ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
