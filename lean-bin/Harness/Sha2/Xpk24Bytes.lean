import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.Kg24Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk24Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk24Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

theorem val0 (w : BitVec 32) :
    BitVec.zeroExtend 8 (BitVec.setWidth 64 (be32 w)) = w.extractLsb' 24 8 := by unfold be32; bv_slice
theorem v320 (w : BitVec 32) :
    BitVec.truncate 8 (be32 w >>> 0) = w.extractLsb' 24 8 := by unfold be32; bv_slice
theorem half0 (w : BitVec 64) : BitVec.truncate 16 (BitVec.truncate 32 (w)) = w.extractLsb' 0 16 := by bv_slice

theorem val1 (w : BitVec 32) :
    BitVec.zeroExtend 8 ((BitVec.setWidth 64 (be32 w) >>> 8)) = w.extractLsb' 16 8 := by unfold be32; bv_slice
theorem v321 (w : BitVec 32) :
    BitVec.truncate 8 (be32 w >>> 8) = w.extractLsb' 16 8 := by unfold be32; bv_slice
theorem half1 (w : BitVec 64) : BitVec.truncate 16 (BitVec.truncate 32 ((w >>> 16))) = w.extractLsb' 16 16 := by bv_slice

theorem val2 (w : BitVec 32) :
    BitVec.zeroExtend 8 ((BitVec.setWidth 64 (be32 w) >>> 16)) = w.extractLsb' 8 8 := by unfold be32; bv_slice
theorem v322 (w : BitVec 32) :
    BitVec.truncate 8 (be32 w >>> 16) = w.extractLsb' 8 8 := by unfold be32; bv_slice
theorem half2 (w : BitVec 64) : BitVec.truncate 16 (BitVec.truncate 32 ((w >>> 32))) = w.extractLsb' 32 16 := by bv_slice

theorem val3 (w : BitVec 32) :
    BitVec.zeroExtend 8 ((BitVec.setWidth 64 (be32 w) >>> 24)) = w.extractLsb' 0 8 := by unfold be32; bv_slice
theorem v323 (w : BitVec 32) :
    BitVec.truncate 8 (be32 w >>> 24) = w.extractLsb' 0 8 := by unfold be32; bv_slice
theorem half3 (w : BitVec 64) : BitVec.truncate 16 (BitVec.truncate 32 ((w >>> 48))) = w.extractLsb' 48 16 := by bv_slice

theorem adr_bytes (sp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (h i : BitVec 32) :
    ((sp + 304#64) ↦ₛ adc layer tree 2#32 0#32 h i) =
      (((sp + 304#64) ↦₈ layer.extractLsb' 0 8) ∗
       ((sp + 305#64) ↦₈ tree.extractLsb' 56 8) ∗
       ((sp + 306#64) ↦₈ tree.extractLsb' 48 8) ∗
       ((sp + 307#64) ↦₈ tree.extractLsb' 40 8) ∗
       ((sp + 308#64) ↦₈ tree.extractLsb' 32 8) ∗
       ((sp + 309#64) ↦₈ tree.extractLsb' 24 8) ∗
       ((sp + 310#64) ↦₈ tree.extractLsb' 16 8) ∗
       ((sp + 311#64) ↦₈ tree.extractLsb' 8 8) ∗
       ((sp + 312#64) ↦₈ tree.extractLsb' 0 8) ∗
       ((sp + 313#64) ↦₈ 2#8) ∗
       ((sp + 314#64) ↦₁₆ 0#16) ∗
       ((sp + 316#64) ↦₁₆ 0#16) ∗
       ((sp + 318#64) ↦₈ h.extractLsb' 24 8) ∗
       ((sp + 319#64) ↦₈ h.extractLsb' 16 8) ∗
       ((sp + 320#64) ↦₈ h.extractLsb' 8 8) ∗
       ((sp + 321#64) ↦₈ h.extractLsb' 0 8) ∗
       ((sp + 322#64) ↦₈ i.extractLsb' 24 8) ∗
       ((sp + 323#64) ↦₈ i.extractLsb' 16 8) ∗
       ((sp + 324#64) ↦₈ i.extractLsb' 8 8) ∗
       ((sp + 325#64) ↦₈ i.extractLsb' 0 8)) := by
  have a : adc layer tree 2#32 0#32 h i = _ := ThashVals16.adc_eq layer tree 2#32 0#32 h i
  rw [a]
  simp only [pointsTo16_split8,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,
    sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd,BitVec.reduceExtractLsb']

theorem nodeOdd (sp w0 w1 w2 : BitVec 64) :
    ((sp + 350#64) ↦ₛ (asBytes w0 w1 w2)) =
      (((sp + 350#64) ↦₁₆ w0.extractLsb' 0 16) ∗
       ((sp + 352#64) ↦₁₆ w0.extractLsb' 16 16) ∗
       ((sp + 354#64) ↦₁₆ w0.extractLsb' 32 16) ∗
       ((sp + 356#64) ↦₁₆ w0.extractLsb' 48 16) ∗
       ((sp + 358#64) ↦₁₆ w1.extractLsb' 0 16) ∗
       ((sp + 360#64) ↦₁₆ w1.extractLsb' 16 16) ∗
       ((sp + 362#64) ↦₁₆ w1.extractLsb' 32 16) ∗
       ((sp + 364#64) ↦₁₆ w1.extractLsb' 48 16) ∗
       ((sp + 366#64) ↦₁₆ w2.extractLsb' 0 16) ∗
       ((sp + 368#64) ↦₁₆ w2.extractLsb' 16 16) ∗
       ((sp + 370#64) ↦₁₆ w2.extractLsb' 32 16) ∗
       ((sp + 372#64) ↦₁₆ w2.extractLsb' 48 16)) := by
  rw [words_le]
  simp only [pointsTo64_split16,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

theorem nodeEven (sp w0 w1 w2 : BitVec 64) :
    ((sp + 326#64) ↦ₛ (asBytes w0 w1 w2)) =
      (((sp + 326#64) ↦₁₆ w0.extractLsb' 0 16) ∗
       ((sp + 328#64) ↦₁₆ w0.extractLsb' 16 16) ∗
       ((sp + 330#64) ↦₁₆ w0.extractLsb' 32 16) ∗
       ((sp + 332#64) ↦₁₆ w0.extractLsb' 48 16) ∗
       ((sp + 334#64) ↦₁₆ w1.extractLsb' 0 16) ∗
       ((sp + 336#64) ↦₁₆ w1.extractLsb' 16 16) ∗
       ((sp + 338#64) ↦₁₆ w1.extractLsb' 32 16) ∗
       ((sp + 340#64) ↦₁₆ w1.extractLsb' 48 16) ∗
       ((sp + 342#64) ↦₁₆ w2.extractLsb' 0 16) ∗
       ((sp + 344#64) ↦₁₆ w2.extractLsb' 16 16) ∗
       ((sp + 346#64) ↦₁₆ w2.extractLsb' 32 16) ∗
       ((sp + 348#64) ↦₁₆ w2.extractLsb' 48 16)) := by
  rw [words_le]
  simp only [pointsTo64_split16,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

theorem packed (sp : BitVec 64) (ac l r : List (BitVec 8)) (ha : ac.length = 22)
    (hl : l.length = 24) (hr : r.length = 24) :
    ((sp + 304#64) ↦ₛ pairBlk (ac) l r) =
       ((sp + 304#64) ↦ₛ ac) ∗ ((sp + 326#64) ↦ₛ l) ∗ ((sp + 350#64) ↦ₛ r) ∗
       ((sp + 374#64) ↦₈ 0x80#8) ∗ ((sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       ((sp + 430#64) ↦₁₆ 0x3006#16) := by
  rw [pointsTo16_eq_pointsToBytes,show unpack16 0x3006#16 =
    [0x06#8, 0x30#8] from rfl]
  simp only [pairBlk,pointsToBytes_append,List.length_append,ha,hl,hr,List.length_singleton,
    List.length_replicate,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd,
    Nat.reduceAdd,sepConj_assoc]



end Harness.Sha2.Xpk24
