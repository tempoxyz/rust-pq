import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32LayerStep
import Harness.Sha2.Xpk32Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 28000000 in
theorem vloop (hx : subroutine_ok Harness.Text.textProg 0x2273d0#64 Xpk32.xpk32Spec)
    (s : State) (sigb : BitVec 64) (seed htsig node : List (BitVec 8)) (l0 : BitVec 32)
    (hseed : seed.length = 32) (hnode : node.length = 32)
    (j rem d X R hp t leaf off0 off : Nat)
    (hrem : 0 < rem) (hjd : j + rem = d) (hd : d < 2 ^ 32) (hXd : d * X ≤ R) (hR64 : R < 2 ^ 64)
    (hsig : d * X ≤ htsig.length) (hX : X = 2144 + 32 * hp) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (ht : t < 2 ^ 64) (hoff1 : off0 ≤ off) (hoff2 : off + 1800 * rem ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233ee8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (j * X))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 R)
    (hx24 : s.readReg64 (.gpr 24#5) = sigb)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 t)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp)
    (hx27 : s.readReg64 (.gpr 27#5) = s.sp + 304#64)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hnext : ∀ s' : State, s'.pc = 0x234064#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → KeepRegsV KT s s' →
      ∀ off' : Nat, off ≤ off' → off' ≤ off + 1800 * rem →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦₃₂ BitVec.ofNat 32 (j + rem - 1)) ∗
         ((s.sp + 272#64) ↦ₛ ((List.range' j rem).foldl (htStep seed htsig hp X) (node, t, leaf)).1) ∗
         memRegion (s.sp + 304#64) 32 ∗ Used off0 off' ∗ Inv s.sp sigb seed htsig ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₃₂ l0) ∗ ((s.sp + 272#64) ↦ₛ node) ∗ memRegion (s.sp + 304#64) 32 ∗
       Used off0 off ∗ Inv s.sp sigb seed htsig ∗ F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine vstep hx s sigb seed htsig node l0 hseed hnode j d X R hp t leaf off0 off
    (by omega) hd hXd hR64 hsig hX hp0 hp32 ht hoff1 (by omega) F target post hpc hrun hal
    hx20 hx21 hx22 hx29 hx24 hx19 hx2 hx23 hx25 hx27 hx28 hx26 ?_
  intro s' hpc' hrun' hal' hsp' g22 g21 g2 g23 hk' off' h1 h2
  have hlen := Xpk32.root_len seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf)
    (ProofLib.ByteSlice.slice htsig (j * X) X) node hp
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [ite_eq_left (by omega)] at hpc'
    refine Harness.Sha2.Sched.pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hk' off' h1 (by omega))
    rw [show j + (0 + 1) - 1 = j by omega]
    rfl
  · rw [ite_eq_right (by omega)] at hpc'
    refine vloop hx s' sigb seed htsig (htStep seed htsig hp X (node, t, leaf) j).1
      (BitVec.ofNat 32 j) hseed hlen (j + 1) r d X R hp (t >>> hp) (t % 2 ^ hp)
      off0 off' hr (by omega) hd hXd hR64 hsig hX hp0 hp32
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht) (by omega) (by omega) F target post hpc' hrun' hal'
      (by rw [hk'.1 20#5 (by decide), hx20]) g21 g22 (by rw [hk'.1 29#5 (by decide), hx29])
      (by rw [hk'.1 24#5 (by decide), hx24]) (by rw [hk'.1 19#5 (by decide), hx19]) g2 g23
      (by rw [hk'.1 25#5 (by decide), hx25]) (by rw [hk'.1 27#5 (by decide), hx27, hsp'])
      (by rw [hk'.1 28#5 (by decide), hx28]) (by rw [hk'.1 26#5 (by decide), hx26]) ?_
      |> Harness.Sha2.Sched.pre_eq (by rw [hsp'])
    intro s'' hpc'' hrun'' hal'' hsp'' hk'' off'' h1' h2'
    refine Harness.Sha2.Sched.pre_eq ?_ (hnext s'' hpc'' hrun'' hal'' (hsp''.trans hsp') (hk'.trans hk'')
      off'' (by omega) (by omega))
    rw [hsp', List.range'_succ, List.foldl_cons, show j + 1 + r - 1 = j + (r + 1) - 1 by omega]
    rfl
termination_by rem
decreasing_by omega


end Harness.Sha2.Vfy32
