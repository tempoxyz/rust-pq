import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg32Trio
import Harness.Sha2.HMsg32Complete
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem short (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (off : Nat)
    (hr : r.length = 32) (hs : seed.length = 32) (hk : root.length = 32)
    (hp : 0 < msg.length) (hl : msg.length < 32)
    (hf : off+4096 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224428#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = pr)
    (x26 : s.readReg64 (.gpr 26#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (next : ∀ t : State, t.pc = 0x2244f8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 24 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       ((s.sp + 48#64) ↦ₛ Spec.sha512 (r ++ seed ++ root ++ msg)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       Buf.spent off 2048 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 24 ∗
       memRegion (s.sp + 48#64) 64 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (trio s hmc pr ps pk r seed root off hr hs hk (by omega)
    (memRegion (s.sp + 48#64) 64 ∗
     (pm ↦ₛ msg) ∗
     C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     stackFrameAt (s.sp - 112#64) 1536 ∗
     F) target post hpc hrun hal x27 x26 x25 ?_)
  · rw [show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536,memRegion_split' (b := (s.sp + 112#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro u up ur ua us u8 u25 ud _ ku
  refine Harness.Sha2.Sched.pre_eq ?_ (complete u hms hmc pm (r ++ seed ++ root) msg (off+96)
    (by rw [List.length_append,List.length_append,hr,hs,hk]) hp hl (by omega)
    (((s.sp + 16#64) ↦₆₄ (newPtr1 (off+32))) ∗
     ((newPtr1 off) ↦ₛ r) ∗
     memRegion (newPtr1 (off+32)) 64 ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
     (pk ↦ₛ root) ∗
     F) target post up ur ua u8 ((ku.1 22#5 (by decide)).trans x22) ((ku.1 23#5 (by decide)).trans x23) u25 ud ?_)
  · rw [us];simp only [Nat.add_assoc,Nat.reduceAdd];frame_perm
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) ((KeepRegsV.mono (rs' := [19#5, 20#5, 24#5]) (by decide) ku).trans kt))
  rw [us]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 16#64) (newPtr1 (off+32))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (newPtr1 off)) hr) ?_
  have e : memRegion (newPtr1 off) 32 ∗ memRegion (newPtr1 (off+32)) 64 ∗
      Buf.spent (off+96) 1408 ⊢ Buf.spent off 2048 := by
    rw [← sepConj_assoc,← Buf.adjacent _ _ _ (by omega)]
    refine Entails.trans (Entails.of_eq ?_) (Buf.prepend off (off+96) 1408 2048 (by omega) (by omega))
    rw [Nat.add_sub_cancel_left]
  refine Mgf.ent1 (by sep_focus) e ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg32
