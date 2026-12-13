import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24LayerSpec
import Harness.Sha2.Vfy24Init
import Harness.Sha2.Vfy24Compare
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

theorem xmssBytes (p : _root_.Spec.Params) (hn : p.n = 24) (hv : p.Valid) :
    p.xmssSigBytes = 1224 + 24*p.hp := by rw [Shake.VfySpec.xmss_eq p hv,hn];omega

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 50000 in
/-- From the FORS public key through all d layers and the actual comparison. -/
theorem rootTest (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk)
    (p : _root_.Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24) (hv : p.Valid)
    (seed root htsig node : List (BitVec 8)) (t l off : Nat) (w : BitVec 64)
    (hseed : seed.length = 24) (hroot : root.length = 24)
    (hsig : htsig.length = p.d * p.xmssSigBytes) (hr : htsig.length < 2^64)
    (hnode : node.length = 24) (ht : t < 2^64) (hl : l < 2^32)
    (hb : off + 1400*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233ad0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 l)
    (x26 : s.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 htsig.length)
    (next : ∀ q : State, q.pc = 0x2338f0#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.htVerify p node htsig seed t l root then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₆₄ w) ∗
       ((s.sp + 256#64) ↦ₛ node) ∗
       memRegion (s.sp + 280#64) 24 ∗
       HeapAt off ∗
       Inv s.sp (0x124468a#64 + BitVec.ofNat 64 p.forsSigBytes) seed htsig ∗
       RootBuf s.sp root ∗ F) post := by
  have h1 := hv.d_ge
  have h2 := hv.d_le
  have h3 := hv.hp_pos
  have h4 := hv.hp_le
  have hX := xmssBytes p hn hv
  have hd : p.d < 2^32 := by omega
  refine vinit s p.d p.forsSigBytes p.hp l (by omega) hd (by omega) hl _ target post
    hpc hrun hal x19 x23 x28 x25 x26 ?_
  intro u up ur ua us u2 u27 u21 ub u22 u25 u26 cu
  rw [pointsTo64_split32 s.sp w]
  refine Harness.Sha2.Sched.pre_eq ?_ (vloop (Xpk24.xpk24_ok hmc hms) u
    (0x124468a#64 + BitVec.ofNat 64 p.forsSigBytes) seed htsig node (w.extractLsb' 0 32) hseed hnode
    0 p.d p.d p.xmssSigBytes htsig.length p.hp t l off off (by omega) (by omega) hd
    (by omega) hr (by omega) hX (by omega) (by omega) ht (Nat.le_refl _) hb
    (((s.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
       RootBuf s.sp root ∗
       F) target post up ur ua
    ((cu.1 20#5 (by decide)).trans x20) (by rw [u21,Nat.zero_mul]) u22 ((cu.1 29#5 (by decide)).trans x29)
    ub ((cu.1 19#5 (by decide)).trans x19) u2 ((cu.1 24#5 (by decide)).trans x24) u25 (by rw [us];exact u27)
    ((cu.1 28#5 (by decide)).trans x28) u26 ?_)
  · rw [us];simp only [Used,Nat.sub_self,memRegion_zero,emp_sepConj];try frame_perm
  intro v vp vr va vs kv last _ _
  rw [us] at vs ⊢
  have hfin := fold_len seed htsig p.hp p.xmssSigBytes (List.range' 0 p.d) (node, t, l) hnode
  refine Harness.Sha2.Sched.pre_eq ?_ (compareRoot hcp v _ root hfin hroot
    ((s.sp ↦₃₂ BitVec.ofNat 32 (0+p.d-1)) ∗
       memRegion (s.sp + 280#64) 24 ∗
       Used off last ∗
       Inv s.sp (0x124468a#64 + BitVec.ofNat 64 p.forsSigBytes) seed htsig ∗
       ((s.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
       F)
    target post vp vr va ?_)
  · rw [vs];frame_perm
  intro q qp qr qa qs res cv
  rw [vs] at qs ⊢
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs ?_ (cv.trans (kv.2.2.trans cu.2.2)))
  · refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_left (Q := F) (entails_anyHeap (((s.sp + 256#64) ↦ₛ ((List.range' 0 p.d).foldl (htStep seed htsig p.hp p.xmssSigBytes) (node, t, l)).1) ∗
       RootBuf s.sp root ∗
       (s.sp ↦₃₂ BitVec.ofNat 32 (0+p.d-1)) ∗
       memRegion (s.sp + 280#64) 24 ∗
       Used off last ∗
       Inv s.sp (0x124468a#64 + BitVec.ofNat 64 p.forsSigBytes) seed htsig ∗
       ((s.sp + 4#64) ↦₃₂ w.extractLsb' 32 32))))
    simp only [sepConj_assoc]
  · rw [res,ht_eq_spec p hf hn hv.lgw_eq p.hp rfl (by omega) hd seed htsig node hnode
      t l ht hl root hseed (by omega) hX]
    simp only [beq_iff_eq]

end Harness.Sha2.Vfy24
