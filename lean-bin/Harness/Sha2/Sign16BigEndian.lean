import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Split
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy16Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude


open Harness.Sha2.Vfy16 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem bigEndian (s : State) (p : Spec.Params) (v : Profile p) (P out md : BitVec 64) (dg : List (BitVec 8)) (hm : dg.length = p.m)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x214404#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (next : ∀ t : State, t.pc = 0x21448c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (p.h-p.hp) →
      t.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((Spec.toInt ((dg.drop p.mdBytes).take p.treeBytes) % 2^64)) →
      t.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((Spec.toInt ((dg.drop (p.mdBytes+p.treeBytes)).take p.leafBytes) % 2^64)) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 p.a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 p.k →
      t.readReg64 (.gpr 28#5) = md →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.mdBytes →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.hp →
      t.readReg64 (.gpr 25#5) = P →
      t.readReg64 (.gpr 22#5) = out → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       ((s.sp + 336#64) ↦₆₄ md) ∗
       ((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (md ↦ₛ dg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       ((s.sp + 336#64) ↦₆₄ md) ∗
       ((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (md ↦ₛ dg) ∗ F) post := by
  have hv := v.valid
  have hmd : p.mdBytes = (p.a * p.k + 7) / 8 := by
    unfold Spec.Params.mdBytes;rw [Nat.mul_comm]
  have htb : p.treeBytes = (p.h - p.hp + 7) / 8 := by
    unfold Spec.Params.treeBytes;rw [Shake.Vfy16.hdiv p hv]
  have hlb : p.leafBytes = (p.hp + 7) / 8 := by
    unfold Spec.Params.leafBytes;rw [Shake.Vfy16.hdiv p hv]
  have hmeq := hv.m_eq
  have hp1 := hv.hp_pos
  have hp9 := hv.hp_le
  have ha14 := hv.a_le
  have hk35 := hv.k_le
  have hak : p.a * p.k ≤ 14 * 35 := Nat.mul_le_mul ha14 hk35
  have hhB : p.h ≤ 22 * 9 := by rw [hv.h_eq];exact Nat.mul_le_mul hv.d_le hp9
  have hh2 : 2 * p.hp ≤ p.h := by rw [hv.h_eq];exact Nat.mul_le_mul_right _ hv.d_ge
  refine sdigA s P md p.m p.h p.hp p.a p.k
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((md ↦ₛ dg) ∗ F) target post hpc hrun hal x25 ?_
  intro u up ur ua us a8 a9 a10 a11 a12 a13 a27 a26 a29 a28 a20 ka
  simp only [← hmd,← htb] at a10 a12 a13 a29
  wp_reframe [md ↦ₛ dg]
  refine dt md dg p.mdBytes p.treeBytes 0 u _ target post (by omega) (by omega) (by omega)
    up ur ua a13 a12 (by rw [a9,List.take_zero]) ?_
  intro w0 wp0 wr wa ws tw kt
  refine sdigB w0 md dg (p.mdBytes+p.treeBytes) p.m p.hp (by omega) (by omega) (by omega)
    (by omega) _ target post wp0 wr wa ((kt.1 10#5 (by decide)).trans a10) ((kt.1 11#5 (by decide)).trans a11) ((kt.1 28#5 (by decide)).trans a28) ((kt.1 20#5 (by decide)).trans a20) ?_
  intro b bp br ba bs b10 b11 b12 kb
  rw [← hlb] at b12
  refine dl md dg (p.mdBytes+p.treeBytes) p.leafBytes 0 b _ target post
    (by omega) (by omega) (by omega) bp br ba b10 b12 b11 ?_
  intro t tp tr ta ts lw kc
  rw [Nat.zero_add] at tw lw
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (bs.trans (ws.trans us)))
    ((((kc.1 8#5 (by decide)).trans (kb.1 8#5 (by decide))).trans (kt.1 8#5 (by decide))).trans a8) (((kc.1 9#5 (by decide)).trans (kb.1 9#5 (by decide))).trans tw) lw ((((kc.1 26#5 (by decide)).trans (kb.1 26#5 (by decide))).trans (kt.1 26#5 (by decide))).trans a26) ((((kc.1 27#5 (by decide)).trans (kb.1 27#5 (by decide))).trans (kt.1 27#5 (by decide))).trans a27) ((((kc.1 28#5 (by decide)).trans (kb.1 28#5 (by decide))).trans (kt.1 28#5 (by decide))).trans a28) ((((kc.1 29#5 (by decide)).trans (kb.1 29#5 (by decide))).trans (kt.1 29#5 (by decide))).trans a29) ((((kc.1 20#5 (by decide)).trans (kb.1 20#5 (by decide))).trans (kt.1 20#5 (by decide))).trans a20) (((((kc.1 25#5 (by decide)).trans (kb.1 25#5 (by decide))).trans (kt.1 25#5 (by decide))).trans (ka.1 25#5 (by decide))).trans x25) (((((kc.1 22#5 (by decide)).trans (kb.1 22#5 (by decide))).trans (kt.1 22#5 (by decide))).trans (ka.1 22#5 (by decide))).trans x22)
    (kc.2.2.trans (kb.2.2.trans (kt.2.2.trans ka.2.2))))
  frame_perm

end Harness.Sha2.Sign16
