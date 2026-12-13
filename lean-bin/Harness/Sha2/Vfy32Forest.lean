import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Finish
import Harness.Sha2.Xpk32Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk32Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)
structure Profile (p : _root_.Spec.Params) : Prop where
  family : p.family = .sha2
  n : p.n = 32
  valid : p.Valid
  k : 2 ≤ p.k
  m0 : 8 ≤ p.m
  m1 : p.m ≤ 64

theorem form (p : _root_.Spec.Params) (v : Profile p) :
    p.sigBytes = 32+p.forsSigBytes+p.d*p.xmssSigBytes := by
  rw [Shake.VfySpec.sig_eq p v.valid,Shake.VfySpec.fors_eq,Shake.VfySpec.xmss_eq p v.valid,v.n]

theorem sigSmall (p : _root_.Spec.Params) (v : Profile p) : p.sigBytes < 2^32 := by
  have dk := Nat.mul_le_mul v.valid.k_le (Nat.add_le_add_right v.valid.a_le 1)
  have dd := Nat.mul_le_mul v.valid.d_le
    (Nat.mul_le_mul_right 32 (Nat.add_le_add_right v.valid.hp_le 67))
  rw [Shake.VfySpec.sig_eq p v.valid,v.n]
  simp only [Nat.reduceAdd,Nat.reduceMul]
  omega

def data (sp dp : BitVec 64) (p : _root_.Spec.Params) (seed sigF md : List (BitVec 8)) (t l : Nat) : Args :=
  ⟨(sp + 272#64), 0x12446a2#64, dp, (sp + 144#64), (sp + 112#64), 0#32,
   BitVec.ofNat 64 t, 3#32, BitVec.ofNat 32 l, seed, sigF, md, p.a, p.k⟩

theorem good (sp dp : BitVec 64) (p : _root_.Spec.Params) (v : Profile p)
    (seed sigF md : List (BitVec 8)) (t l : Nat) (hs : seed.length = 32) (fs : sigF.length = p.forsSigBytes) (mdlen : md.length = p.mdBytes) :
    Good (data sp dp p seed sigF md t l) 32 := by
  have full := sigSmall p v
  rw [form p v] at full
  have hmin : p.mdBytes ≤ p.m := by rw [v.valid.m_eq];omega
  have := v.m1
  refine ⟨hs,?_,?_,?_,?_,v.valid.a_pos,v.valid.a_le,v.k,v.valid.k_le⟩
  · simp only [data,fs,Shake.VfySpec.fors_eq,v.n];exact Nat.le_refl _
  · simp only [data,mdlen,_root_.Spec.Params.mdBytes,Nat.mul_comm p.k];exact Nat.le_refl _
  · simp only [data,fs];omega
  · simp only [data,mdlen];omega

theorem pubLen (d : Args) : (Fpk32.result d).length = 32 :=
  sha512From_take_length _ _ _ (seedSt512_length _)

/- The cached states, address and stack are disjoint from the output,
the in-place vector in the caller and the signature. -/
set_option maxHeartbeats 16000000 in
theorem callForest (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (d : Args) (off : Nat)
    (g : Good d 32) (budget : off+9500 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224dc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = ret)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 d.a)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k)
    (x3 : s.readReg64 (.gpr 3#5) = d.sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 d.sig.length)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x7 : s.readReg64 (.gpr 7#5) = d.ctx)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t → ∀ last : Nat, last ≤ off+9000 →
      SepWP Harness.Text.textProg target t
      ((d.out ↦ₛ Fpk32.result d) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       XEnv d.ctx d.pk ∗
       stackFrameAt s.sp 7088 ∗
       (s.sp ↦₆₄ d.ap) ∗
       HeapAt last ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) (last - off) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion d.out 32 ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       XEnv d.ctx d.pk ∗
       stackFrameAt s.sp 7088 ∗
       (s.sp ↦₆₄ d.ap) ∗
       HeapAt off ∗ F) post := by
  refine SepWP.call_subroutine_frame (Fpk32.fpk32_ok hms hmc)
    (x := (d,off)) (F := (Fifteens ∗ F))
    hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Fpk32.fpk32Spec]
    rw [sepConj_assoc,satisfies_pure_sepConj]
    refine ⟨⟨x0,x1,x2,x3,x4,x5,x6,x7,g,budget⟩,Satisfies.mono (Entails.of_eq ?_) hm⟩
    simp only [XEnv,sepConj_assoc];frame_perm
  · intro R sf _ h;simp only [Fpk32.fpk32Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro R code sf _ h;simp only [Fpk32.fpk32Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    simp only [Fpk32.fpk32Spec,Buf.spent,sepExists_sepConj_left,sepExists_sepConj_right,sepConj_assoc]
    refine SepWP.exists_elim fun last => ?_
    refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.pure_elim (φ := off ≤ last ∧ last ≤ 0x1000000 ∧ last ≤ off+9000)
      (fun h => next t tp tr ta ts ct last h.2.2))
    simp only [XEnv,newPtr1,sepConj_assoc];frame_perm

end Harness.Sha2.Vfy32
