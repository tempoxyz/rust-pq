import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Check
import Harness.Sha2.Xpk32Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk32Ok
import Harness.Sha2.Kg32Ok
import Harness.Sha2.SeedCtx32Ok
import Harness.Shake.Vfy32Blk
import Harness.Shake.Params16
import Harness.Sha2.HMsg32Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


theorem hLength (p : _root_.Spec.Params) (v : Profile p) (r seed root msg : List (BitVec 8)) :
    (_root_.Spec.Hmsg p r seed root msg).length = p.m := by
  rw [← HMsg32.reference p v.family v.n,_root_.Spec.mgf1,List.length_take]
  have h := Mgf.T_length (r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg))
    ((p.m+64-1)/64)
  unfold Mgf.T at h
  rw [h]
  omega

theorem callMessage (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (p : _root_.Spec.Params) (v : Profile p)
    (vec pr ps prp pm : BitVec 64) (r seed root msg : List (BitVec 8)) (off : Nat)
    (hseed : seed.length = 32) (hroot : root.length = 32)
    (hrlen : r.length = 32) (hm0 : 0 < msg.length) (hml : msg.length < 2^32) (hb : off+10000 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2241a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = ret)
    (x0 : s.readReg64 (.gpr 0#5) = vec)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 p.m)
    (x2 : s.readReg64 (.gpr 2#5) = pr)
    (x3 : s.readReg64 (.gpr 3#5) = ps)
    (x4 : s.readReg64 (.gpr 4#5) = prp)
    (x5 : s.readReg64 (.gpr 5#5) = pm)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t → ∀ (cap : Nat) (dp : BitVec 64) (last : Nat),
      last ≤ off+5000 →
      SepWP Harness.Text.textProg target t
      ((vec ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((vec + 8#64) ↦₆₄ dp) ∗
       ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ _root_.Spec.Hmsg p r seed root msg) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (prp ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 _root_.Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* _root_.Spec.SHA512.K) ∗
       HeapAt last ∗
       stackFrameAt s.sp 2048 ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion vec 24 ∗
       stackFrameAt s.sp 2048 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (prp ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 _root_.Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* _root_.Spec.SHA512.K) ∗
       HeapAt off ∗ F) post := by
  refine SepWP.call_subroutine_frame (HMsg32.hMsg32_ok hms hmc)
    (x := (vec,p.m,pr,ps,prp,pm,r,seed,root,msg,off)) (F := F)
    hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R h
    simp only [HMsg32.hMsg32Spec]
    rw [sepConj_assoc,satisfies_pure_sepConj]
    exact ⟨⟨x0,x1,x2,x3,x4,x5,x6,hrlen,hseed,hroot,hm0,hml,v.m0,v.m1,hb⟩,by simpa only [sepConj_assoc] using h⟩
  · intro R sf _ h;simp only [HMsg32.hMsg32Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro R code sf _ h;simp only [HMsg32.hMsg32Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    simp only [HMsg32.hMsg32Spec,sepExists_sepConj_left,sepConj_assoc]
    refine SepWP.exists_elim fun cap => SepWP.exists_elim fun dp => SepWP.exists_elim fun last => ?_
    refine SepWP.pure_elim fun h => ?_
    rw [HMsg32.reference p v.family v.n]
    simpa only [HeapAt,sepConj_assoc] using next t tp tr ta ts ct cap dp last h.2.2

end Harness.Sha2.Vfy32
