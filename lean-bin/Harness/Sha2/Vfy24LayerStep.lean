import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24LayerCall
import Harness.Sha2.Vfy24LayerHead
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)
set_option maxHeartbeats 26000000 in
theorem vstep (hx : subroutine_ok Harness.Text.textProg 0x220380#64 Xpk24.xpk24Spec)
    (s : State) (sigb : BitVec 64) (seed htsig node : List (BitVec 8)) (l0 : BitVec 32)
    (hseed : seed.length = 24) (hnode : node.length = 24)
    (j d X R hp t leaf off0 off : Nat)
    (hjd : j < d) (hd : d < 2 ^ 32) (hXd : d * X ≤ R) (hR64 : R < 2 ^ 64)
    (hsig : d * X ≤ htsig.length) (hX : X = 1224 + 24 * hp) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (ht : t < 2 ^ 64) (hoff1 : off0 ≤ off) (hoff2 : off + 1400 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233afc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (j * X))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 R)
    (hx23 : s.readReg64 (.gpr 23#5) = sigb)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp)
    (hx27 : s.readReg64 (.gpr 27#5) = s.sp + 280#64)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = d then 0x233c30#64 else 0x233afc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ((j + 1) * X) →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (t >>> hp) →
      KeepRegsV KT s s' → ∀ off' : Nat, off ≤ off' → off' ≤ off + 1400 →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦₃₂ BitVec.ofNat 32 j) ∗
         ((s.sp + 256#64) ↦ₛ (htStep seed htsig hp X (node, t, leaf) j).1) ∗
         memRegion (s.sp + 280#64) 24 ∗ Used off0 off' ∗ Inv s.sp sigb seed htsig ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₃₂ l0) ∗ ((s.sp + 256#64) ↦ₛ node) ∗ memRegion (s.sp + 280#64) 24 ∗
       Used off0 off ∗ Inv s.sp sigb seed htsig ∗ F) post := by
  have hjX : (j + 1) * X ≤ d * X := Nat.mul_le_mul_right X hjd
  have hsl : (ProofLib.ByteSlice.slice htsig (j * X) X).length = X :=
    ProofLib.ByteSlice.slice_length htsig (j * X) X (by rw [Nat.succ_mul] at hjX; omega)
  have hX32 : X < 2 ^ 32 := by omega
  have hfoc : j * X + X ≤ htsig.length := by rw [Nat.succ_mul] at hjX; omega
  simp only [Used, Inv]
  rw [pointsToBytes_focus sigb htsig (j * X) X hfoc]
  refine vhead s sigb j X R hp l0 (by rw [Nat.succ_mul] at hjX; omega) hR64
    (by omega) (by omega) _ target post hpc hrun hal hx20 hx21 hx22 hx29 hx23 hx19 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 e0 e1 e2 e3 e4 e5 e6 e7 hk1
  refine Harness.Sha2.Sched.pre_eq ?_ (call_xpk24 hx s1 (s.sp + 280#64) (sigb + BitVec.ofNat 64 (j * X))
    (s.sp + 256#64) (s.sp + 136#64) (ProofLib.ByteSlice.slice htsig (j * X) X) node seed (BitVec.ofNat 32 j)
    (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf) hp off hseed hnode (by omega) (by omega)
    hp0 (by omega) hoff2 ((sigb ↦ₛ (htsig.take (j*X))) ∗
       ((sigb + BitVec.ofNat 64 (j*X+X)) ↦ₛ (htsig.drop (j*X+X))) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗
       F) 0x233b34#64 target post hpc1 hrun1 hal1 hlr1 e0 e1
    (by rw [e2, hx2, trunc64]) e3 (by rw [e4, hsl]) e5 e6 (by rw [e7, hx24]) ?_)
  · rw [hsp1];frame_perm
  intro sf hpcf hrunf half hspf hcsf off' h1 h2 h3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  refine Harness.Sha2.Sched.pre_eq ?_ (vtail sf (Xpk24.root seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf) (ProofLib.ByteSlice.slice htsig (j * X) X) node hp) node (Xpk24.root_len ..) hnode j d X t hp
    (by omega) hd (by omega) ht hp32 (XEnv (s.sp + 136#64) seed ∗
       (s.sp ↦₃₂ BitVec.ofNat 32 j) ∗
       ((sigb + BitVec.ofNat 64 (j * X)) ↦ₛ ProofLib.ByteSlice.slice htsig (j * X) X) ∗
       stackFrameAt s.sp 10048 ∗
       HeapAt off' ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) (off' - off) ∗
       (sigb ↦ₛ (htsig.take (j*X))) ∗
       ((sigb + BitVec.ofNat 64 (j*X+X)) ↦ₛ (htsig.drop (j*X+X))) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗
       F) target post hpcf hrunf half
    (by rw [c27, hk1.1 27#5 (by decide), hx27, hspf, hsp1])
    (by rw [c22, hk1.1 22#5 (by decide), hx22])
    (by rw [c21, hk1.1 21#5 (by decide), hx21])
    (by rw [c20, hk1.1 20#5 (by decide), hx20])
    (by rw [c24, hk1.1 24#5 (by decide), hx24])
    (by rw [c25, hk1.1 25#5 (by decide), hx25])
    (by rw [c26, hk1.1 26#5 (by decide), hx26])
    (by rw [c28, hk1.1 28#5 (by decide), hx28]) ?_)
  · rw [hspf,hsp1];frame_perm
  intro s' hpc' hrun' hal' hsp' g22 g21 g2 g24 hk'
  refine SepWP.weaken_pre ?_ (hnext s' hpc' hrun' hal' (hsp'.trans (hspf.trans hsp1)) g22 g21 g2 g24
    ?_ off' h1 h3)
  · rw [hspf, hsp1]
    simp only [Used, Inv, htStep]
    rw [pointsToBytes_focus sigb htsig (j * X) X hfoc, ← heap_acc off0 off off' hoff1 h1 h2]
    refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
      (a := (s.sp + 280#64)) (n := 24) (Xpk24.root_len ..)) ?_
    exact Entails.of_eq (by frame_perm)
  · refine ⟨fun r hr => ?_, trivial, hk'.2.2.trans (cv.trans hk1.2.2)⟩
    rw [hk'.1 r hr]
    simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h
    · rw [c19, hk1.1 _ (by decide)]
    · rw [c20, hk1.1 _ (by decide)]
    · rw [c23, hk1.1 _ (by decide)]
    · rw [c25, hk1.1 _ (by decide)]
    · rw [c26, hk1.1 _ (by decide)]
    · rw [c27, hk1.1 _ (by decide)]
    · rw [c28, hk1.1 _ (by decide)]
    · rw [show sf.readReg64 (.gpr 29#5) = s1.readReg64 (.gpr 29#5) from cfp, hk1.1 _ (by decide)]


end Harness.Sha2.Vfy24
