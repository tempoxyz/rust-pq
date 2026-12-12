import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk32Marshal
import Harness.Sha2.Xpk32Ascend
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

private theorem byte0 (w : BitVec 64) :
    BitVec.zeroExtend 8 (w) = w.extractLsb' 0 8 := by bv_slice
private theorem byte1 (w : BitVec 64) :
    BitVec.zeroExtend 8 ((w >>> 8)) = w.extractLsb' 8 8 := by bv_slice
private theorem byte2 (w : BitVec 64) :
    BitVec.zeroExtend 8 ((w >>> 16)) = w.extractLsb' 16 8 := by bv_slice
private theorem byte3 (w : BitVec 64) :
    BitVec.zeroExtend 8 ((w >>> 24)) = w.extractLsb' 24 8 := by bv_slice
private theorem byte4 (w : BitVec 64) :
    BitVec.zeroExtend 8 ((w >>> 32)) = w.extractLsb' 32 8 := by bv_slice
private theorem byte5 (w : BitVec 64) :
    BitVec.zeroExtend 8 ((w >>> 40)) = w.extractLsb' 40 8 := by bv_slice
private theorem byte6 (w : BitVec 64) :
    BitVec.zeroExtend 8 ((w >>> 48)) = w.extractLsb' 48 8 := by bv_slice
private theorem byte7 (w : BitVec 64) :
    BitVec.zeroExtend 8 ((w >>> 56)) = w.extractLsb' 56 8 := by bv_slice

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32000 in
theorem store_result (s : State) (out w0 w1 w2 w3 : BitVec 64)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 : BitVec 8) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227974#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (data : Output s w0 w1 w2 w3)
    (next : ∀ (t : State) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8),
      d0 = w0.extractLsb' 0 8 →
      d1 = w0.extractLsb' 8 8 →
      d2 = w0.extractLsb' 16 8 →
      d3 = w0.extractLsb' 24 8 →
      d4 = w0.extractLsb' 32 8 →
      d5 = w0.extractLsb' 40 8 →
      d6 = w0.extractLsb' 48 8 →
      d7 = w0.extractLsb' 56 8 →
      d8 = w1.extractLsb' 0 8 →
      d9 = w1.extractLsb' 8 8 →
      d10 = w1.extractLsb' 16 8 →
      d11 = w1.extractLsb' 24 8 →
      d12 = w1.extractLsb' 32 8 →
      d13 = w1.extractLsb' 40 8 →
      d14 = w1.extractLsb' 48 8 →
      d15 = w1.extractLsb' 56 8 →
      d16 = w2.extractLsb' 0 8 →
      d17 = w2.extractLsb' 8 8 →
      d18 = w2.extractLsb' 16 8 →
      d19 = w2.extractLsb' 24 8 →
      d20 = w2.extractLsb' 32 8 →
      d21 = w2.extractLsb' 40 8 →
      d22 = w2.extractLsb' 48 8 →
      d23 = w2.extractLsb' 56 8 →
      d24 = w3.extractLsb' 0 8 →
      d25 = w3.extractLsb' 8 8 →
      d26 = w3.extractLsb' 16 8 →
      d27 = w3.extractLsb' 24 8 →
      d28 = w3.extractLsb' 32 8 →
      d29 = w3.extractLsb' 40 8 →
      d30 = w3.extractLsb' 48 8 →
      d31 = w3.extractLsb' 56 8 →
      t.pc = 0x227a78#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ out) ∗
       (out ↦₈ d0) ∗
       ((out + 1#64) ↦₈ d1) ∗
       ((out + 2#64) ↦₈ d2) ∗
       ((out + 3#64) ↦₈ d3) ∗
       ((out + 4#64) ↦₈ d4) ∗
       ((out + 5#64) ↦₈ d5) ∗
       ((out + 6#64) ↦₈ d6) ∗
       ((out + 7#64) ↦₈ d7) ∗
       ((out + 8#64) ↦₈ d8) ∗
       ((out + 9#64) ↦₈ d9) ∗
       ((out + 10#64) ↦₈ d10) ∗
       ((out + 11#64) ↦₈ d11) ∗
       ((out + 12#64) ↦₈ d12) ∗
       ((out + 13#64) ↦₈ d13) ∗
       ((out + 14#64) ↦₈ d14) ∗
       ((out + 15#64) ↦₈ d15) ∗
       ((out + 16#64) ↦₈ d16) ∗
       ((out + 17#64) ↦₈ d17) ∗
       ((out + 18#64) ↦₈ d18) ∗
       ((out + 19#64) ↦₈ d19) ∗
       ((out + 20#64) ↦₈ d20) ∗
       ((out + 21#64) ↦₈ d21) ∗
       ((out + 22#64) ↦₈ d22) ∗
       ((out + 23#64) ↦₈ d23) ∗
       ((out + 24#64) ↦₈ d24) ∗
       ((out + 25#64) ↦₈ d25) ∗
       ((out + 26#64) ↦₈ d26) ∗
       ((out + 27#64) ↦₈ d27) ∗
       ((out + 28#64) ↦₈ d28) ∗
       ((out + 29#64) ↦₈ d29) ∗
       ((out + 30#64) ↦₈ d30) ∗
       ((out + 31#64) ↦₈ d31) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ out) ∗
       (out ↦₈ z0) ∗
       ((out + 1#64) ↦₈ z1) ∗
       ((out + 2#64) ↦₈ z2) ∗
       ((out + 3#64) ↦₈ z3) ∗
       ((out + 4#64) ↦₈ z4) ∗
       ((out + 5#64) ↦₈ z5) ∗
       ((out + 6#64) ↦₈ z6) ∗
       ((out + 7#64) ↦₈ z7) ∗
       ((out + 8#64) ↦₈ z8) ∗
       ((out + 9#64) ↦₈ z9) ∗
       ((out + 10#64) ↦₈ z10) ∗
       ((out + 11#64) ↦₈ z11) ∗
       ((out + 12#64) ↦₈ z12) ∗
       ((out + 13#64) ↦₈ z13) ∗
       ((out + 14#64) ↦₈ z14) ∗
       ((out + 15#64) ↦₈ z15) ∗
       ((out + 16#64) ↦₈ z16) ∗
       ((out + 17#64) ↦₈ z17) ∗
       ((out + 18#64) ↦₈ z18) ∗
       ((out + 19#64) ↦₈ z19) ∗
       ((out + 20#64) ↦₈ z20) ∗
       ((out + 21#64) ↦₈ z21) ∗
       ((out + 22#64) ↦₈ z22) ∗
       ((out + 23#64) ↦₈ z23) ∗
       ((out + 24#64) ↦₈ z24) ∗
       ((out + 25#64) ↦₈ z25) ∗
       ((out + 26#64) ↦₈ z26) ∗
       ((out + 27#64) ↦₈ z27) ∗
       ((out + 28#64) ↦₈ z28) ∗
       ((out + 29#64) ↦₈ z29) ∗
       ((out + 30#64) ↦₈ z30) ∗
       ((out + 31#64) ↦₈ z31) ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨x15, x14, x13, x12⟩ := data
  wp_sym_steps 65
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact byte0 w0
  · exact byte1 w0
  · exact byte2 w0
  · exact byte3 w0
  · exact byte4 w0
  · exact byte5 w0
  · exact byte6 w0
  · exact byte7 w0
  · exact byte0 w1
  · exact byte1 w1
  · exact byte2 w1
  · exact byte3 w1
  · exact byte4 w1
  · exact byte5 w1
  · exact byte6 w1
  · exact byte7 w1
  · exact byte0 w2
  · exact byte1 w2
  · exact byte2 w2
  · exact byte3 w2
  · exact byte4 w2
  · exact byte5 w2
  · exact byte6 w2
  · exact byte7 w2
  · exact byte0 w3
  · exact byte1 w3
  · exact byte2 w3
  · exact byte3 w3
  · exact byte4 w3
  · exact byte5 w3
  · exact byte6 w3
  · exact byte7 w3
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32000 in
theorem write_result (s : State) (out : BitVec 64) (root : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227974#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (data : Result s root)
    (next : ∀ t : State, t.pc = 0x227a78#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ out) ∗
       (out ↦ₛ root) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion out 32 ∗ F) post := by
  obtain ⟨w0, w1, w2, w3,rfl,hd⟩ := data
  rw [memRegion_split' (b := out) (N := 32) (n := 1) (k := 31)
      (b' := (out + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := (out + 1#64)) (N := 31) (n := 1) (k := 30)
      (b' := (out + 2#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 2#64)) (N := 30) (n := 1) (k := 29)
      (b' := (out + 3#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 3#64)) (N := 29) (n := 1) (k := 28)
      (b' := (out + 4#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 4#64)) (N := 28) (n := 1) (k := 27)
      (b' := (out + 5#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 5#64)) (N := 27) (n := 1) (k := 26)
      (b' := (out + 6#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 6#64)) (N := 26) (n := 1) (k := 25)
      (b' := (out + 7#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 7#64)) (N := 25) (n := 1) (k := 24)
      (b' := (out + 8#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 8#64)) (N := 24) (n := 1) (k := 23)
      (b' := (out + 9#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 9#64)) (N := 23) (n := 1) (k := 22)
      (b' := (out + 10#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 10#64)) (N := 22) (n := 1) (k := 21)
      (b' := (out + 11#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 11#64)) (N := 21) (n := 1) (k := 20)
      (b' := (out + 12#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 12#64)) (N := 20) (n := 1) (k := 19)
      (b' := (out + 13#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 13#64)) (N := 19) (n := 1) (k := 18)
      (b' := (out + 14#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 14#64)) (N := 18) (n := 1) (k := 17)
      (b' := (out + 15#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 15#64)) (N := 17) (n := 1) (k := 16)
      (b' := (out + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 16#64)) (N := 16) (n := 1) (k := 15)
      (b' := (out + 17#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 17#64)) (N := 15) (n := 1) (k := 14)
      (b' := (out + 18#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 18#64)) (N := 14) (n := 1) (k := 13)
      (b' := (out + 19#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 19#64)) (N := 13) (n := 1) (k := 12)
      (b' := (out + 20#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 20#64)) (N := 12) (n := 1) (k := 11)
      (b' := (out + 21#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 21#64)) (N := 11) (n := 1) (k := 10)
      (b' := (out + 22#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 22#64)) (N := 10) (n := 1) (k := 9)
      (b' := (out + 23#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 23#64)) (N := 9) (n := 1) (k := 8)
      (b' := (out + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 24#64)) (N := 8) (n := 1) (k := 7)
      (b' := (out + 25#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 25#64)) (N := 7) (n := 1) (k := 6)
      (b' := (out + 26#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 26#64)) (N := 6) (n := 1) (k := 5)
      (b' := (out + 27#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 27#64)) (N := 5) (n := 1) (k := 4)
      (b' := (out + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 28#64)) (N := 4) (n := 1) (k := 3)
      (b' := (out + 29#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 29#64)) (N := 3) (n := 1) (k := 2)
      (b' := (out + 30#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 30#64)) (N := 2) (n := 1) (k := 1)
      (b' := (out + 31#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc,memRegion_one,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z31 => ?_
  refine SepWP.exists_elim fun z30 => ?_
  refine SepWP.exists_elim fun z29 => ?_
  refine SepWP.exists_elim fun z28 => ?_
  refine SepWP.exists_elim fun z27 => ?_
  refine SepWP.exists_elim fun z26 => ?_
  refine SepWP.exists_elim fun z25 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z23 => ?_
  refine SepWP.exists_elim fun z22 => ?_
  refine SepWP.exists_elim fun z21 => ?_
  refine SepWP.exists_elim fun z20 => ?_
  refine SepWP.exists_elim fun z19 => ?_
  refine SepWP.exists_elim fun z18 => ?_
  refine SepWP.exists_elim fun z17 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z15 => ?_
  refine SepWP.exists_elim fun z14 => ?_
  refine SepWP.exists_elim fun z13 => ?_
  refine SepWP.exists_elim fun z12 => ?_
  refine SepWP.exists_elim fun z11 => ?_
  refine SepWP.exists_elim fun z10 => ?_
  refine SepWP.exists_elim fun z9 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z7 => ?_
  refine SepWP.exists_elim fun z6 => ?_
  refine SepWP.exists_elim fun z5 => ?_
  refine SepWP.exists_elim fun z4 => ?_
  refine SepWP.exists_elim fun z3 => ?_
  refine SepWP.exists_elim fun z2 => ?_
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine store_result s out w0 w1 w2 w3 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 F target post hpc hrun hal hd ?_
  intro t d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31
  subst d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31
  simp only [asBytes,unpack64,List.cons_append,List.nil_append,pointsToBytes_cons,pointsToBytes_nil,
    sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next
  exact next t

end Harness.Sha2.Xpk32
