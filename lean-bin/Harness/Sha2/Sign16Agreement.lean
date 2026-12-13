import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Foliage
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Sha2.Vfy16Forest
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
arm64_proof_prelude

def recoverArgs (sp : BitVec 64) (d : Info) (md ptr : BitVec 64)
    (bytes : List (BitVec 8)) (a k : Nat) : Forest.Args :=
  ⟨(sp + 520#64), ptr, md, d.seed, (sp + 352#64), 0#32, d.tree, 3#32, d.kp,
   d.pk, signedForest d bytes a k, bytes, a, k⟩

theorem goodRequest (sp : BitVec 64) (d : Info) (md ptr : BitVec 64)
    (bytes : List (BitVec 8)) (a k : Nat)
    (g : Valid d 16) (ha : 0 < a) (hA : a ≤ 14) (hk0 : 2 ≤ k) (hk : k ≤ 35)
    (hbl : bytes.length < 2^32) (hL : (a*k+7)/8 ≤ bytes.length) :
    Forest.Good (recoverArgs sp d md ptr bytes a k) 16 := by
  refine ⟨g.pk,?_,hL,?_,hbl,ha,hA,hk0,hk⟩
  · simp only [recoverArgs,lenSigned];rw [Nat.mul_comm k,Nat.mul_assoc];exact Nat.le_refl _
  · simp only [recoverArgs,lenSigned];have := length205 a k hA hk;omega

def forestPK (d : Info) (bytes : List (BitVec 8)) (a k : Nat) :=
  Fpk16.result (recoverArgs 0 d 0 0 bytes a k)

theorem pubLength (d : Info) (bytes : List (BitVec 8)) (a k : Nat) :
    (forestPK d bytes a k).length = 16 := Vfy16.pubLen _

/-- Algorithm 16 and the subsequent Algorithm 17 on the very same signature. -/
theorem forestAgrees (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16)
    (v : p.Valid) (hk : 2 ≤ p.k) (d : Info) (g : Valid d 16)
    (md : List (BitVec 8)) (hml : md.length = p.mdBytes) (hm : md.length < 2^32)
    (ad : Spec.Adrs) (hl : ad.layer = 0) (ht : ad.tree = d.tree.toNat)
    (hy : ad.typ = 3) (hkp : ad.keypair = d.kp.toNat) :
    signedForest d md p.a p.k = Spec.forsSign p md d.sk d.pk ad ∧
    forestPK d md p.a p.k = Spec.forsPkFromSig p (Spec.forsSign p md d.sk d.pk ad) md d.pk ad := by
  have e : signedForest d md p.a p.k = Spec.forsSign p md d.sk d.pk ad :=
    forest_ref p hf hn v.a_le v.k_le d g md ad hl ht hy hkp
  have good := goodRequest 0 d 0 0 md p.a p.k g v.a_pos v.a_le hk v.k_le hm
    (by rw [hml,Spec.Params.mdBytes,Nat.mul_comm p.k];exact Nat.le_refl _)
  refine ⟨e,?_⟩
  rw [← e]
  exact Fpk16.reference p hf hn good rfl rfl ad hl ht hy hkp

end Harness.Sha2.Sign16
