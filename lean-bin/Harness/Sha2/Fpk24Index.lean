import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Regs
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Fpk16 (add32_val add_ult lsl_val sw_ze mask31)

set_option maxHeartbeats 16000000 in
theorem index (s : State) (d : Args) (dp : BitVec 64) (i : Nat)
    (g : Good d 24) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e900#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d i)
    (next : ∀ t : State, t.pc = 0x21e928#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Index t d i →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (IndexMem s.sp d dp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (IndexMem s.sp d dp ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27⟩ := r
  have hd : i < d.digits.length := by rw [d.dl];exact hi
  have m := g.index_bound hi
  rw [Args.index,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hd,Option.getD_some] at m
  have hsum : d.digits[i] + i*2^d.a < 2^32 := by omega
  have lt : i < 2^60 := by have := g.km;omega
  have ha := g.am
  have hs := g.range hi
  have sl := g.sl
  have x := Shake.Fpk24.enc_focus dp d.digits i hd
  rw [← Shake.Fpk24.shl2 i lt] at x
  simp only [IndexMem,x] at next ⊢
  wp_sym_steps 5
  have m31 : ∀ z ≤ 14, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 z)) &&&
      133143986207#64 = BitVec.ofNat 64 z := by decide
  simp only [m31 _ ha, sw_ze,lsl_val i d.a (by omega) (by omega)]
  wp_sym_steps 1
  simp only [add_ult _ _ hsum, Bool.false_eq_true,ite_false,add32_val _ _ hsum]
  wp_sym_steps 4
  have safe : (BitVec.ofNat 64 d.sig.length).ult
      (BitVec.ofNat 64 (d.start 24 i) + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,decide_eq_false_iff_not];omega
  simp only [safe,Bool.false_eq_true,ite_false]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> try assumption
    simp only [Args.index,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hd,
      Option.getD_some,Nat.add_comm]
  · simp [wp_norm]

end Harness.Sha2.Fpk24
