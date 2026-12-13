import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Roll
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32
arm64_proof_prelude

namespace Reduce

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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 38000000 in
theorem deposit (s : State) (d : Info) (out : BitVec 64) (j m : Nat) (v : Spec.SHA512.State)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 : BitVec 8)
    (hj : j < m) (hm : m ≤ 64) (ho : out = (s.sp + BitVec.ofNat 64 (9472+32*j)))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ce0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Finish s d m j) (u : RoundState s v) (hb : s.readReg64 (.gpr 13#5) = v.2.1)
    (next : ∀ (t : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8),
      b0 = (rev64 (v.1 + (iv d).1)).extractLsb' 0 8 →
      b1 = (rev64 (v.1 + (iv d).1)).extractLsb' 8 8 →
      b2 = (rev64 (v.1 + (iv d).1)).extractLsb' 16 8 →
      b3 = (rev64 (v.1 + (iv d).1)).extractLsb' 24 8 →
      b4 = (rev64 (v.1 + (iv d).1)).extractLsb' 32 8 →
      b5 = (rev64 (v.1 + (iv d).1)).extractLsb' 40 8 →
      b6 = (rev64 (v.1 + (iv d).1)).extractLsb' 48 8 →
      b7 = (rev64 (v.1 + (iv d).1)).extractLsb' 56 8 →
      b8 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 0 8 →
      b9 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 8 8 →
      b10 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 16 8 →
      b11 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 24 8 →
      b12 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 32 8 →
      b13 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 40 8 →
      b14 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 48 8 →
      b15 = (rev64 (v.2.1 + (iv d).2.1)).extractLsb' 56 8 →
      b16 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 0 8 →
      b17 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 8 8 →
      b18 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 16 8 →
      b19 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 24 8 →
      b20 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 32 8 →
      b21 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 40 8 →
      b22 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 48 8 →
      b23 = (rev64 (v.2.2.1 + (iv d).2.2.1)).extractLsb' 56 8 →
      b24 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 0 8 →
      b25 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 8 8 →
      b26 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 16 8 →
      b27 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 24 8 →
      b28 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 32 8 →
      b29 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 40 8 →
      b30 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 48 8 →
      b31 = (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 56 8 →
      t.pc = (if j+1 = m then 0x229e14#64 else 0x2298ac#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → Step t d m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦₈ b0) ∗
       ((out + 1#64) ↦₈ b1) ∗
       ((out + 2#64) ↦₈ b2) ∗
       ((out + 3#64) ↦₈ b3) ∗
       ((out + 4#64) ↦₈ b4) ∗
       ((out + 5#64) ↦₈ b5) ∗
       ((out + 6#64) ↦₈ b6) ∗
       ((out + 7#64) ↦₈ b7) ∗
       ((out + 8#64) ↦₈ b8) ∗
       ((out + 9#64) ↦₈ b9) ∗
       ((out + 10#64) ↦₈ b10) ∗
       ((out + 11#64) ↦₈ b11) ∗
       ((out + 12#64) ↦₈ b12) ∗
       ((out + 13#64) ↦₈ b13) ∗
       ((out + 14#64) ↦₈ b14) ∗
       ((out + 15#64) ↦₈ b15) ∗
       ((out + 16#64) ↦₈ b16) ∗
       ((out + 17#64) ↦₈ b17) ∗
       ((out + 18#64) ↦₈ b18) ∗
       ((out + 19#64) ↦₈ b19) ∗
       ((out + 20#64) ↦₈ b20) ∗
       ((out + 21#64) ↦₈ b21) ∗
       ((out + 22#64) ↦₈ b22) ∗
       ((out + 23#64) ↦₈ b23) ∗
       ((out + 24#64) ↦₈ b24) ∗
       ((out + 25#64) ↦₈ b25) ∗
       ((out + 26#64) ↦₈ b26) ∗
       ((out + 27#64) ↦₈ b27) ∗
       ((out + 28#64) ↦₈ b28) ∗
       ((out + 29#64) ↦₈ b29) ∗
       ((out + 30#64) ↦₈ b30) ∗
       ((out + 31#64) ↦₈ b31) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((out ↦₈ z0) ∗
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
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x22, x21, x2, x3, x4, x5⟩ := r
  obtain ⟨x16, x15, x10, x8, x14, x17, x11, x12⟩ := u
  have te : BitVec.ofNat 64 (j+1) = BitVec.ofNat 64 m ↔ j+1=m := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have adr : (s.sp + 9472#64 + (BitVec.ofNat 64 j <<< 5)) = out := by
    rw [ho,BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega : 32*j < 2^64),Nat.mod_eq_of_lt (by omega : 9472+32*j < 2^64)]
    omega
  have eq : s.sp &&& 15#64 = 0#64 := eq_of_beq hal
  have h : s.sp.toNat % 16 = 0 := by
    have hv := congrArg BitVec.toNat eq
    rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at hv
    exact hv
  have clean : out &&& 15#64 = 0#64 := by
    rw [ho]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have al : out ||| 8#64 = out+8#64 := by
    symm
    apply BitVec.add_eq_or_of_and_eq_zero
    rw [show 8#64 = 15#64 &&& 8#64 from rfl,← BitVec.and_assoc,clean]
    rfl
  wp_sym_steps 7
  rw [adr]
  clear ho adr
  wp_sym_steps 70
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact byte0 (rev64 (v.1 + (iv d).1))
  · exact byte1 (rev64 (v.1 + (iv d).1))
  · exact byte2 (rev64 (v.1 + (iv d).1))
  · exact byte3 (rev64 (v.1 + (iv d).1))
  · exact byte4 (rev64 (v.1 + (iv d).1))
  · exact byte5 (rev64 (v.1 + (iv d).1))
  · exact byte6 (rev64 (v.1 + (iv d).1))
  · exact byte7 (rev64 (v.1 + (iv d).1))
  · exact byte0 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte1 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte2 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte3 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte4 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte5 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte6 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte7 (rev64 (v.2.1 + (iv d).2.1))
  · exact byte0 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte1 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte2 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte3 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte4 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte5 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte6 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte7 (rev64 (v.2.2.1 + (iv d).2.2.1))
  · exact byte0 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · exact byte1 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · exact byte2 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · exact byte3 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · exact byte4 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · exact byte5 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · exact byte6 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · exact byte7 (rev64 (v.2.2.2.1 + (iv d).2.2.2.1))
  · simp [wp_norm,Shake.Fpk24.add1,te]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Shake.Fpk24.add1] <;> first | assumption | rfl
  · simp [wp_norm]

end Reduce

end Harness.Sha2.FBatch32
