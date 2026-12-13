import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Short
import Harness.Sha2.HMsg16Long
import Harness.Sha2.HMsg16Append
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem inner (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (off : Nat)
    (hr : r.length = 16) (hs : seed.length = 16) (hk : root.length = 16)
    (hp : 0 < msg.length) (hhi : msg.length < 2^32) (hf : off+4096 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (if msg.length < 16 then 0x21627c#64 else 0x215dcc#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = pr)
    (x27 : s.readReg64 (.gpr 27#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x24 : s.readReg64 (.gpr 24#5) = 32#64)
    (next : ∀ t : State, t.pc = 0x21635c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 88#64) ↦₆₄ 32#64) ∗
       ((s.sp + 112#64) ↦ₛ Spec.sha256 (r ++ seed ++ root ++ msg)) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 16#64) 64 ∗
       memRegion (s.sp + 144#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       Buf.spent off 2048 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 88#64) ↦₆₄ 32#64) ∗
       memRegion (s.sp + 112#64) 32 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 16#64) 64 ∗
       memRegion (s.sp + 144#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       HeapAt off ∗ F) post := by
  by_cases small : msg.length < 16
  · rw [ite_eq_left small] at hpc
    refine Harness.Sha2.Sched.pre_eq ?_ (short s hms hmc pr ps pk pm r seed root msg off
      hr hs hk hp small (by omega) (((s.sp + 88#64) ↦₆₄ 32#64) ∗ memRegion (s.sp + 200#64) 232 ∗
       memRegion (s.sp + 16#64) 64 ∗
       memRegion (s.sp + 144#64) 32 ∗ F)
      target post hpc hrun hal x28 x27 x25 x22 x23 ?_)
    · rw [memRegion_split' (b := (s.sp + 176#64)) (N := 256) (n := 24) (k := 232)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
    intro u up ur ua us ku
    rw [← us]
    refine Mgf.pf (by sep_focus) (fromShort u _ target post up ur ua
      ((ku.1 24#5 (by decide)).trans x24) ?_)
    intro t tp tr ta ts kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ku.trans kt))
    rw [us]
    rw [memRegion_split' (b := (s.sp + 176#64)) (N := 256) (n := 24) (k := 232)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  · rw [ite_eq_right small] at hpc
    refine Harness.Sha2.Sched.pre_eq ?_ (long s hms hmc pr ps pk pm r seed root msg off
      hr hs hk (by omega) hhi (by omega) (((s.sp + 88#64) ↦₆₄ 32#64) ∗ memRegion (s.sp + 8#64) 8 ∗ F)
      target post hpc hrun hal x28 x27 x25 x22 x23 ?_)
    · frame_perm
    intro u up ur ua us ku
    rw [← us]
    refine Mgf.pf (by sep_focus) (fromLong u _ target post up ur ua
      ((ku.1 24#5 (by decide)).trans x24) ?_)
    intro t tp tr ta ts kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ku.trans kt))
    rw [us]
    frame_perm

end Harness.Sha2.HMsg16
