import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Trim
import Harness.Sha2.HMsg16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem finishMask (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (vec seedp : BitVec 64) (seed : List (BitVec 8)) (m off : Nat)
    (hs : seed.length = 64) (hm : 8 ≤ m) (hm1 : m ≤ 64) (hf : off+3520 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216230#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = vec)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x21 : s.readReg64 (.gpr 21#5) = seedp)
    (x24 : s.readReg64 (.gpr 24#5) = 32#64)
    (next : ∀ (t : State) (ptr : BitVec 64) (last : Nat), t.pc = 0x2164d0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = vec →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 21#5) = 0#64 →
      off ≤ last → last ≤ off+2624 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((s.sp + 184#64) ↦₆₄ ptr) ∗
       ((s.sp + 192#64) ↦₆₄ 0#64) ∗
       (seedp ↦ₛ seed) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       memRegion (s.sp + 144#64) 32 ∗
       memRegion (s.sp + 200#64) 232 ∗
       memRegion (s.sp + 432#64) 32 ∗
       stackFrameAt s.sp 720 ∗
       (ptr ↦ₛ Spec.mgf1 Spec.sha256 32 seed m) ∗
       HeapAt last ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((seedp ↦ₛ seed) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       memRegion (s.sp + 144#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       memRegion (s.sp + 432#64) 32 ∗
       stackFrameAt s.sp 720 ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (makeMask s hms hmc vec seedp seed m off hs hm hm1 hf
    (memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 208#64) 224 ∗
       memRegion (s.sp + 432#64) 8 ∗
     F) target post hpc hrun hal x19 x20 x21 x24 ?_)
  · rw [memRegion_split' (b := (s.sp + 144#64)) (N := 32) (n := 24) (k := 8)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide), memRegion_split' (b := (s.sp + 176#64)) (N := 256) (n := 32) (k := 224)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide), memRegion_split' (b := (s.sp + 432#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro u dst b up ur ua us u19 u20 u24 l h cu
  have run : m ≤ (stream seed ((m+31)/32)).length := by rw [stream_length];omega
  refine Harness.Sha2.Sched.pre_eq ?_ (trim u hmc vec dst (stream seed ((m+31)/32)) m b hm run (by omega)
    (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*((m+31)/32))) ∗
       ((s.sp + 448#64) ↦₆₄ dst) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*((m+31)/32))) ∗
     (seedp ↦ₛ seed) ∗
     SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
     memRegion (s.sp + 144#64) 24 ∗
     memRegion (s.sp + 168#64) 8 ∗
     memRegion (s.sp + 200#64) 8 ∗
     memRegion (s.sp + 208#64) 224 ∗
     memRegion (s.sp + 432#64) 8 ∗
     stackFrameAt (s.sp - 112#64) 608 ∗
     anyHeap ∗
     F)
    target post up ur ua u19 u20 u24 ?_)
  · rw [us,show stackFrameAt s.sp 720 = _ from stackFrameAt_split s.sp 112 608,memRegion_split' (b := (s.sp + 176#64)) (N := 32) (n := 24) (k := 8)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro t tp tr ta ts t19 t20 t21 ct
  refine SepWP.weaken_pre ?_ (next t (newPtr1 b) (b+m) tp tr ta (ts.trans us)
    t19 t20 t21 (by omega) (by omega) (ct.trans cu))
  rw [us,show stackFrameAt s.sp 720 = _ from stackFrameAt_split s.sp 112 608,memRegion_split' (b := (s.sp + 144#64)) (N := 32) (n := 24) (k := 8)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 200#64)) (N := 232) (n := 8) (k := 224)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 432#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  have spec : Spec.mgf1 Spec.sha256 32 seed m = (stream seed ((m+31)/32)).take m := by
    unfold Spec.mgf1 stream
    rw [show m+32-1 = m+31 by omega]
  rw [spec]
  have c := Mgf.cells24 (s.sp + 440#64) (BitVec.ofNat 64 (32*((m+31)/32))) dst (BitVec.ofNat 64 (32*((m+31)/32)))
  simp only [BitVec.add_assoc s.sp,BitVec.reduceAdd] at c
  refine Mgf.ent1 (by sep_focus) c ?_
  refine Mgf.ent2 (A := (dst ↦ₛ (stream seed ((m+31)/32)))) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
