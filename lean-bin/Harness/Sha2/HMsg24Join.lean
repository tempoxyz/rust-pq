import Harness.Sha2.HMsg24Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg24Pair
import Harness.Sha2.HMsg24Enter
import Harness.Sha2.HMsg24Inner
import Harness.Sha2.HMsg24Append
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem reclaim (off hi : Nat) (r seed : List (BitVec 8))
    (hr : r.length = 24) (hrs : (r ++ seed).length = 48) (hle : off+72 ≤ hi)
    (hf : hi ≤ 0x1000000) :
    ((newPtr1 off) ↦ₛ r) ∗ ((newPtr1 (off+24)) ↦ₛ (r ++ seed)) ∗
      memRegion (newPtr1 (off+72)) (hi-(off+72)) ⊢ memRegion (newPtr1 off) (hi-off) := by
  refine Entails.trans (sepConj_mono (pointsToBytes_entails_memRegion_of_length hr)
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hrs))) ?_
  rw [← sepConj_assoc,← Buf.adjacent _ _ _ (by omega)]
  apply Entails.of_eq
  simpa only [Nat.add_sub_cancel_left] using Buf.join off (off+72) hi (by omega) hle hf

set_option maxHeartbeats 12000000 in
theorem makeSeed (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (vec pr ps pk pm : BitVec 64) (m : Nat)
    (r seed root msg : List (BitVec 8)) (off : Nat)
    (hr : r.length = 24) (hs : seed.length = 24) (hk : root.length = 24)
    (hp : 0 < msg.length) (hhi : msg.length < 2^32) (hf : off+4200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x21d574#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 24#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 24#64)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (x27 : s.readReg64 (.gpr 27#5) = pr)
    (x26 : s.readReg64 (.gpr 26#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m)
    (x20 : s.readReg64 (.gpr 20#5) = vec)
    (next : ∀ (t : State) (hi : Nat), t.pc = 0x21d728#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 20#5) = vec →
      t.readReg64 (.gpr 21#5) = (newPtr1 hi) →
      t.readReg64 (.gpr 24#5) = 48#64 →
      off+72 ≤ hi → hi ≤ off+2120 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 24#64) 24 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 192 ∗
       memRegion (s.sp + 48#64) 64 ∗
       stackFrameAt s.sp 1648 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((newPtr1 hi) ↦ₛ (r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg))) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       HeapAt (hi+112) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 0#64) ∗
       ((s.sp + 32#64) ↦₆₄ 1#64) ∗
       ((s.sp + 40#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 192 ∗
       memRegion (s.sp + 48#64) 64 ∗
       stackFrameAt s.sp 1648 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       HeapAt off ∗ F) post := by
  have hrs : (r ++ seed).length = 48 := by rw [List.length_append,hr,hs]
  have hhash : (Spec.sha512 (r ++ seed ++ root ++ msg)).length = 64 := Mgf.sha512_len _
  refine Harness.Sha2.Sched.pre_eq ?_ (pair s hmc vec pr ps pk pm m msg.length r seed off hr hs (by omega)
    (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 192 ∗
     memRegion (s.sp + 48#64) 64 ∗
     stackFrameAt (s.sp - 112#64) 1536 ∗
     (pk ↦ₛ root) ∗
     (pm ↦ₛ msg) ∗
     C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     F)
    target post hpc hrun hal lr x0 x1 x2 x3 x4 x27 x26 x25 x22 x23 x19 x20 ?_)
  · rw [show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]; frame_perm
  intro u up ur ua us u27 u26 u25 u22 u23 u19 u20 u24 cu
  rw [← us]
  refine Mgf.pf (by sep_focus) (choose u msg.length hhi _ target post up ur ua u22 u24 ?_)
  intro v vp vr va vs v24 kv
  refine Harness.Sha2.Sched.pre_eq ?_ (inner v hms hmc pr ps pk pm r seed root msg (off+72) hr hs hk hp hhi (by omega)
    (((s.sp + 32#64) ↦₆₄ (newPtr1 (off+24))) ∗
     ((s.sp + 40#64) ↦₆₄ 48#64) ∗
     ((newPtr1 off) ↦ₛ r) ∗
     ((newPtr1 (off+24)) ↦ₛ (r ++ seed)) ∗
     F)
    target post vp vr va ((kv.1 27#5 (by decide)).trans u27) ((kv.1 26#5 (by decide)).trans u26) ((kv.1 25#5 (by decide)).trans u25) ((kv.1 22#5 (by decide)).trans u22) ((kv.1 23#5 (by decide)).trans u23) v24 ?_)
  · rw [vs,us,show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]; frame_perm
  intro w wp wr wa ws kw
  rw [vs,us]
  simp only [Buf.spent,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun hi => ?_
  refine Mgf.pf (P' := ⌜off+72 ≤ hi ∧ hi ≤ 0x1000000 ∧ hi ≤ off+72+2048⌝ ∗ _)
    (by sep_focus) (SepWP.pure_elim fun ⟨hi0,hi1,hi2⟩ => ?_)
  refine Harness.Sha2.Sched.pre_eq ?_ (appendHash w hmc (newPtr1 (off+24)) (r ++ seed) (Spec.sha512 (r ++ seed ++ root ++ msg)) hi hrs hhash (by omega)
    ((pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
     C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 112#64) 192 ∗
     stackFrameAt (s.sp - 112#64) 1536 ∗
     ((newPtr1 off) ↦ₛ r) ∗
     memRegion (newPtr1 (off+72)) (hi-(off+72)) ∗
     F)
    target post wp wr wa ((kw.1 24#5 (by decide)).trans v24) ?_)
  · rw [ws,vs,us,show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536];frame_perm
  intro t tp tr ta ts t21 t24 kt
  refine SepWP.weaken_pre ?_ (next t hi tp tr ta (ts.trans (ws.trans (vs.trans us)))
    ((kt.1 19#5 (by decide)).trans ((kw.1 19#5 (by decide)).trans ((kv.1 19#5 (by decide)).trans u19))) ((kt.1 20#5 (by decide)).trans ((kw.1 20#5 (by decide)).trans ((kv.1 20#5 (by decide)).trans u20)))
    t21 t24 hi0 (by omega) (kt.2.2.trans (kw.2.2.trans (kv.2.2.trans cu))))
  rw [ws,vs,us,show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]
  refine Mgf.ent1 (by sep_focus) (reclaim off hi r seed hr hrs hi0 hi1) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (s.sp + 48#64)) hhash) ?_
  have hc := Mgf.cells24 (s.sp + 24#64) 112#64 (newPtr1 hi) 48#64
  simp only [BitVec.add_assoc s.sp,BitVec.reduceAdd] at hc
  refine Mgf.ent1 (A := ((s.sp + 24#64) ↦₆₄ 112#64) ∗
       ((s.sp + 32#64) ↦₆₄ (newPtr1 hi)) ∗
       ((s.sp + 40#64) ↦₆₄ 48#64)) (by sep_focus) hc ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg24
