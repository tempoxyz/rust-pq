/- FIPS 205, Algorithm 7, lines 1–7. The arithmetic is independent of
the target architecture; specialize the same nibble argument at all widths. -/
import HarnessX86.Frame
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits

structure D where
  pc : Nat
  n : Nat

abbrev d16 : D := ⟨0x2097d0,16⟩
abbrev d24 : D := ⟨0x20fb70,24⟩
abbrev d32 : D := ⟨0x216250,32⟩

theorem fill_eq (x : Bytes) (b inp bits total : Nat) (h : bits < b) :
    Spec.base2bFill x b inp bits total = Spec.base2bFill x b (inp + 1) (bits + 8) (total * 256 + x[inp]!.toNat) := by
  rw [Spec.base2bFill, ite_eq_left h, Nat.shiftLeft_eq]

theorem fill_done (x : Bytes) (b inp bits total : Nat) (h : ¬ bits < b) :
    Spec.base2bFill x b inp bits total = (inp, bits, total) := by
  rw [Spec.base2bFill, ite_eq_right h]

/-- The two digits of each byte, high nibble first. -/
def digs (msg : Bytes) : List Nat := msg.flatMap fun b => [b.toNat / 16, b.toNat % 16]

@[simp] theorem digs_length (l : Bytes) : (digs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [digs, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

theorem digs_take_succ (l : Bytes) (i : Nat) (h : i < l.length) :
    digs (l.take (i + 1)) = digs (l.take i) ++ [l[i].toNat / 16, l[i].toNat % 16] := by
  rw [List.take_succ_eq_append_getElem h]; unfold digs; rw [List.flatMap_append]; rfl

theorem go_digs (msg : Bytes) (m : Nat) :
    ∀ i T, i + m ≤ msg.length →
      Spec.base2bGo msg 4 (2 * m) i 0 T = digs ((msg.drop i).take m) := by
  induction m with
  | zero => intro i T _; simp [Spec.base2bGo, digs]
  | succ m ih =>
    intro i T hi
    have hi' : i < msg.length := by omega
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Spec.base2bGo]
    rw [fill_eq msg 4 i 0 T (by omega), fill_done msg 4 (i + 1) 8 _ (by omega)]
    simp only
    rw [Spec.base2bGo, fill_done msg 4 (i + 1) (8 - 4) _ (by omega)]
    simp only
    rw [ih (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hi', List.take_succ_cons]
    simp only [digs, List.flatMap_cons, List.cons_append, List.nil_append]
    have hb := msg[i].isLt
    have he : msg[i]! = msg[i] := by simp [hi']
    rw [he]
    congr 1
    · rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.reduceSub, Nat.reducePow]; omega
    congr 1
    · simp only [Nat.reduceSub, Nat.shiftRight_zero, Nat.reducePow]; omega

theorem sum_le (l : List Nat) (hl : ∀ x ∈ l, x ≤ 15) : l.sum ≤ 15 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x (by simp)
    have := ih (fun z hz => hl z (by simp [hz]))
    simp only [List.sum_cons, List.length_cons]; omega

theorem foldl_csum (l : List Nat) (hl : ∀ x ∈ l, x ≤ 15) :
    ∀ c, l.foldl (fun c x => c + (16 - 1 - x)) c = c + (15 * l.length - l.sum) := by
  induction l with
  | nil => intro c; simp
  | cons x l ih =>
    intro c
    have hx := hl x (by simp)
    have hsum := sum_le l (fun z hz => hl z (by simp [hz]))
    rw [List.foldl_cons, ih (fun z hz => hl z (by simp [hz])), List.sum_cons, List.length_cons]
    omega

theorem csum_digits (X : Nat) (hX : X < 2 ^ 16) :
    Spec.base2b (Spec.toByte X 2) 4 3 = [(X >>> 12) % 16, (X >>> 8) % 16, (X >>> 4) % 16] := by
  have h1 : Spec.toByte X 2 = [BitVec.ofNat 8 (X >>> 8), BitVec.ofNat 8 X] := by
    simp [Spec.toByte, List.range_succ]
  rw [Spec.base2b, h1, Spec.base2bGo, fill_eq _ 4 0 0 0 (by omega), fill_done _ 4 1 8 _ (by omega)]
  simp only
  rw [Spec.base2bGo, fill_done _ 4 1 (8 - 4) _ (by omega)]
  simp only
  rw [Spec.base2bGo, fill_eq _ 4 1 (8 - 4 - 4) _ (by omega), fill_done _ 4 2 _ _ (by omega)]
  simp only [Spec.base2bGo, List.getElem!_cons_zero, List.getElem!_cons_succ, BitVec.toNat_ofNat,
    Nat.reduceSub, Nat.reduceAdd, Nat.shiftRight_zero]
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega⟩

theorem digs_le (msg : Bytes) : ∀ x ∈ digs msg, x ≤ 15 := by
  intro x hx
  simp only [digs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨b, _, hb⟩ := hx
  have := b.isLt
  rcases hb with rfl | rfl <;> omega

theorem sum_take_succ (l : List Nat) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i] := by
  rw [List.take_succ_eq_append_getElem h, List.sum_append]; simp

def total (ds : List Nat) := 15 * ds.length - ds.sum

def check (c : Nat) := [(c/256)%16,(c/16)%16,c%16]

def digits (msg : Bytes) := digs msg ++ check (total (digs msg))

theorem digits_length (msg : Bytes) : (digits msg).length = 2*msg.length+3 := by
  rw [digits,List.length_append,digs_length];rfl

theorem digits_le (msg : Bytes) : ∀ x ∈ digits msg, x ≤ 15 := by
  intro x hx
  rw [digits,List.mem_append] at hx
  rcases hx with h|h
  · exact digs_le _ _ h
  · simp [check] at h;omega

theorem spec (p : Spec.Params) (lg : p.lgw = 4) (h1 : p.len1 = 2*p.n) (h2 : p.len2 = 3)
    (sm : p.n ≤ 32) (msg : Bytes) (hm : msg.length = p.n) :
    Spec.wotsDigits p msg = digits msg := by
  have b : Spec.base2b msg 4 (2*p.n) = digs msg := by
    rw [Spec.base2b,go_digs msg p.n 0 0 (by omega),List.drop_zero,List.take_of_length_le (by omega)]
  have hw : p.w = 16 := by simp only [Spec.Params.w,lg]
  simp only [Spec.wotsDigits,h1,h2,hw,lg,b]
  rw [foldl_csum _ (digs_le msg) 0,show (3*4+7)/8 = 2 from rfl]
  change _ ++ Spec.base2b (Spec.toByte ((0+total (digs msg)) <<< 4) 2) 4 3 = _
  have hi : total (digs msg) ≤ 960 := by unfold total; rw [digs_length,hm];omega
  rw [csum_digits _ (by rw [Nat.shiftLeft_eq];omega),digits,check]
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.reducePow,List.append_cancel_left_eq,
    List.cons.injEq,and_true]
  omega

end Digits
end HarnessX86.Process
