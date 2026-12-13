import Harness.Sha2.Vfy24Code
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)
/-- One layer as the binary computes it: state `(node, tree, leaf)`. -/
def htStep (seed htsig : List (BitVec 8)) (hp X : Nat) (st : List (BitVec 8) × Nat × Nat) (j : Nat) :
    List (BitVec 8) × Nat × Nat :=
  (Xpk24.root seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 st.2.1) (BitVec.ofNat 32 st.2.2)
      (ProofLib.ByteSlice.slice htsig (j * X) X) st.1 hp,
    st.2.1 >>> hp, st.2.1 % 2 ^ hp)

def XEnv (seedp : BitVec 64) (seed : List (BitVec 8)) : SepProp :=
  ((seedp + 64#64) ↦ₛ enc32 (seedSt seed)) ∗
       KTab ∗
       (seedp ↦ₛ C512.enc64 (seedSt512 seed)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens

def Inv (sp sigb : BitVec 64) (seed htsig : List (BitVec 8)) : SepProp :=
  XEnv (sp + 136#64) seed ∗ (sigb ↦ₛ htsig) ∗ stackFrameAt sp 10048

/-- The call to `xmss_pk_from_sig::<24>`. -/
theorem call_xpk24 (h : subroutine_ok Harness.Text.textProg 0x220380#64 Xpk24.xpk24Spec)
    (s : State) (out sigp msgp seedp : BitVec 64) (sig msg seed : List (BitVec 8))
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hp off0 : Nat)
    (hseed : seed.length = 24) (hmsg : msg.length = 24) (hsig : 1224 + 24 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hp0 : 0 < hp) (hhp : hp < 2 ^ 20) (hoff : off0 + 1400 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220380#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp)
    (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = kp) (hx3 : s.readReg64 (.gpr 3#5) = sigp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length)
    (hx5 : s.readReg64 (.gpr 5#5) = msgp) (hx6 : s.readReg64 (.gpr 6#5) = seedp)
    (hx7 : s.readReg64 (.gpr 7#5) = tree)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → ∀ off : Nat,
      off0 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1400 →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Xpk24.root seed layer tree kp sig msg hp) ∗ (msgp ↦ₛ msg) ∗
         XEnv seedp seed ∗ (sigp ↦ₛ sig) ∗ (s.sp ↦₃₂ layer) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off ∗
         stackFrameAt s.sp 10048 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ XEnv seedp seed ∗ (sigp ↦ₛ sig) ∗ (s.sp ↦₃₂ layer) ∗
       HeapAt off0 ∗ stackFrameAt s.sp 10048 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0)) (F := F)
    hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [Xpk24.xpk24Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hseed, hmsg, hsig, hsl, hp0, hhp, hoff⟩,
      by refine Satisfies.mono (Entails.of_eq ?_) hm';simp only [XEnv,sepConj_assoc];frame_perm⟩
  · intro R' sf _ h
    simp only [Xpk24.xpk24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Xpk24.xpk24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [Xpk24.xpk24Spec, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
    refine SepWP.exists_elim fun off => ?_
    have key : SepWP Harness.Text.textProg target sf
        (⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 1400⌝ ∗
          ((out ↦ₛ Xpk24.root seed layer tree kp sig msg hp) ∗ (msgp ↦ₛ msg) ∗
           XEnv seedp seed ∗ (sigp ↦ₛ sig) ∗ (s.sp ↦₃₂ layer) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off ∗
           stackFrameAt s.sp 10048 ∗ F)) post :=
      SepWP.pure_elim fun ⟨h1, h2, h3⟩ => hnext sf hpc' hrun' hal' hsp' hcs off h1 h2 h3
    refine Harness.Sha2.Sched.pre_eq ?_ key
    simp only [XEnv,sepConj_assoc];frame_perm


end Harness.Sha2.Vfy24
