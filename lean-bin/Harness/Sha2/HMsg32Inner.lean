import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg32Short
import Harness.Sha2.HMsg32Long
import Harness.Sha2.HMsg32Append
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem inner (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (off : Nat)
    (hr : r.length = 32) (hs : seed.length = 32) (hk : root.length = 32)
    (hp : 0 < msg.length) (hhi : msg.length < 2^32) (hf : off+4096 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (if msg.length < 32 then 0x224428#64 else 0x224248#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = pr)
    (x26 : s.readReg64 (.gpr 26#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x24 : s.readReg64 (.gpr 24#5) = 64#64)
    (next : ∀ t : State, t.pc = 0x224508#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ 64#64) ∗
       ((s.sp + 48#64) ↦ₛ Spec.sha512 (r ++ seed ++ root ++ msg)) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 192 ∗
       Buf.spent off 2048 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 64#64) ∗
       memRegion (s.sp + 48#64) 64 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 192 ∗
       HeapAt off ∗ F) post := by
  by_cases small : msg.length < 32
  · rw [ite_eq_left small] at hpc
    refine Harness.Sha2.Sched.pre_eq ?_ (short s hms hmc pr ps pk pm r seed root msg off
      hr hs hk hp small (by omega) (((s.sp + 24#64) ↦₆₄ 64#64) ∗ memRegion (s.sp + 136#64) 168 ∗ F)
      target post hpc hrun hal x27 x26 x25 x22 x23 ?_)
    · rw [memRegion_split' (b := (s.sp + 112#64)) (N := 192) (n := 24) (k := 168)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
    intro u up ur ua us ku
    rw [← us]
    refine Mgf.pf (by sep_focus) (fromShort u _ target post up ur ua
      ((ku.1 24#5 (by decide)).trans x24) ?_)
    intro t tp tr ta ts kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ku.trans kt))
    rw [us]
    rw [memRegion_split' (b := (s.sp + 112#64)) (N := 192) (n := 24) (k := 168)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  · rw [ite_eq_right small] at hpc
    refine Harness.Sha2.Sched.pre_eq ?_ (long s hms hmc pr ps pk pm r seed root msg off
      hr hs hk (by omega) hhi (by omega) (((s.sp + 24#64) ↦₆₄ 64#64) ∗ memRegion (s.sp + 16#64) 8 ∗ F)
      target post hpc hrun hal x27 x26 x25 x22 x23 ?_)
    · rw [memRegion_split' (b := (s.sp + 112#64)) (N := 192) (n := 128) (k := 64)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
    intro u up ur ua us ku
    rw [← us]
    refine Mgf.pf (by sep_focus) (fromLong u _ target post up ur ua
      ((ku.1 24#5 (by decide)).trans x24) ?_)
    intro t tp tr ta ts kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ku.trans kt))
    rw [us]
    rw [memRegion_split' (b := (s.sp + 112#64)) (N := 192) (n := 128) (k := 64)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm

end Harness.Sha2.HMsg32
