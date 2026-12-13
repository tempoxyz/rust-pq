import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Enter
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
import Harness.Shake.Vfy16Main
import Harness.Shake.Xmss16Node
import Harness.Shake.Vfy32Args
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


open Harness.Shake.Vfy16 (umaddl_ka mulN addN z32 beqN call_withContext)
open Harness.Shake.Xmss16 (Saved)

def Constants : SepProp :=
  C512.stateMem true 0x2002b0#64 _root_.Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* _root_.Spec.SHA512.K) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       ForsTyp

def verdict (p : _root_.Spec.Params) (r seed root msg sigF htsig : List (BitVec 8)) : Bool :=
  _root_.Spec.htVerify p (_root_.Spec.forsPkFromSig p sigF ((_root_.Spec.Hmsg p r seed root msg).take p.mdBytes) seed (Shake.VfySpec.forsAdrs (treeB p (_root_.Spec.Hmsg p r seed root msg)) (leafB p (_root_.Spec.Hmsg p r seed root msg)))) htsig seed (treeB p (_root_.Spec.Hmsg p r seed root msg)) (leafB p (_root_.Spec.Hmsg p r seed root msg)) root

theorem verdict_spec (p : _root_.Spec.Params) (v : Profile p) (msg sig pk : List (BitVec 8)) (h : sig.length = p.sigBytes) :
    _root_.Spec.slhVerifyInternal p msg sig pk =
      verdict p (sig.take 32) (pk.take 32) ((pk.drop 32).take 32) msg ((sig.drop 32).take p.forsSigBytes) (sig.drop (32+p.forsSigBytes)) := by
  unfold verdict
  rw [← v.n]
  rw [_root_.Spec.slhVerifyInternal,ite_eq_right (fun bad => bad h)]
  have ht (b : List (BitVec 8)) : _root_.Spec.digestTree p b = treeB p b := by
    simp only [_root_.Spec.digestTree,treeB,Shake.Vfy16.hdiv p v.valid]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 v.valid.tree_le)]
  have hl (b : List (BitVec 8)) : _root_.Spec.digestLeaf p b = leafB p b := by
    simp only [_root_.Spec.digestLeaf,leafB,Shake.Vfy16.hdiv p v.valid]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by have := v.valid.hp_le;omega : p.hp ≤ 64))]
  have hb0 : _root_.Spec.block p pk 0 = pk.take p.n := by simp [_root_.Spec.block]
  have hb1 : _root_.Spec.block p pk 1 = (pk.drop p.n).take p.n := by simp [_root_.Spec.block]
  simp only [hb0,hb1,ht,hl,Shake.VfySpec.forsAdrs]

theorem splitInputs (p : _root_.Spec.Params) (v : Profile p) (pk sig : List (BitVec 8)) (hpk : pk.length = 64) (hs : sig.length = p.sigBytes) :
    ((0x1244642#64 ↦ₛ pk)) ∗ ((0x1244682#64 ↦ₛ sig)) =
    (0x1244642#64 ↦ₛ (pk.take 32)) ∗
       (0x1244662#64 ↦ₛ ((pk.drop 32).take 32)) ∗
       (0x1244682#64 ↦ₛ (sig.take 32)) ∗
       (0x12446a2#64 ↦ₛ ((sig.drop 32).take p.forsSigBytes)) ∗
       ((0x12446a2#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ (sig.drop (32+p.forsSigBytes))) := by
  have len := form p v
  rw [pointsToBytes_partition 0x1244642#64 pk 32 (by omega),
    List.take_of_length_le (l := pk.drop 32) (by simp [hpk]),
    show 0x1244642#64 + BitVec.ofNat 64 32 = 0x1244662#64 from rfl,
    pointsToBytes_partition 0x1244682#64 sig 32 (by omega),
    show 0x1244682#64 + BitVec.ofNat 64 32 = 0x12446a2#64 from rfl,
    pointsToBytes_partition 0x12446a2#64 (sig.drop 32) p.forsSigBytes (by simp;omega),
    List.drop_drop,sepConj_assoc]
  <;> try rw [Nat.add_comm p.forsSigBytes 32]

end Harness.Sha2.Vfy32
