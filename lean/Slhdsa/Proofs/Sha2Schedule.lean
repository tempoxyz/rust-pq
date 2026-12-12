import Spec.Sha512

/-! The portable and Arm kernels consume the FIPS 180-4 schedule as they
compute it. These lemmas characterize each word of the complete specification
schedule without assuming anything about how a kernel stores its prefix. -/

namespace slhdsa

/-- Algebraic forms of Ch and Maj used by both portable compressors. -/
theorem sha2_choose {n : Nat} (x y z : BitVec n) :
    z ^^^ (x &&& (y ^^^ z)) = (x &&& y) ^^^ (~~~x &&& z) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem sha2_majority {n : Nat} (x y z : BitVec n) :
    (x &&& y) ||| ((x ||| y) &&& z) = (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem repeat_succ {α} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) := rfl

section
open Spec.SHA256

theorem app_left (l : List Word) (x : Word) (i : Nat) (h : i < l.length) :
    (l ++ [x])[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem app_right (l : List Word) (x : Word) : (l ++ [x])[l.length]! = x := by
  simp

theorem repeat_length (l : List Word) (n : Nat) :
    (Nat.repeat scheduleStep n l).length = l.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeat_succ, scheduleStep, ih]; omega

theorem repeat_prefix (l : List Word) (n m i : Nat) (h : i < l.length + n) (hm : n ≤ m) :
    (Nat.repeat scheduleStep m l)[i]! = (Nat.repeat scheduleStep n l)[i]! := by
  induction m with
  | zero => rw [show n = 0 by omega]
  | succ m ih =>
    by_cases hn : n = m + 1
    · rw [hn]
    · rw [← ih (by omega), repeat_succ]
      have hl := repeat_length l m
      generalize Nat.repeat scheduleStep m l = R at hl ⊢
      simp only [scheduleStep]
      exact app_left _ _ _ (by omega)

theorem schedule_lt16 (B : Spec.Bytes) (k : Nat) (hk : k < 16) :
    (schedule B)[k]! = word B (4 * k) := by
  rw [schedule, repeat_prefix _ 0 48 k (by simp [blockWords]; omega) (by omega)]
  simp [Nat.repeat, blockWords, hk]

theorem schedule_rec (B : Spec.Bytes) (k : Nat) (hk1 : 16 ≤ k) (hk2 : k < 64) :
    (schedule B)[k]! = ssig1 (schedule B)[k - 2]! + (schedule B)[k - 7]! +
      ssig0 (schedule B)[k - 15]! + (schedule B)[k - 16]! := by
  have hb : (blockWords B).length = 16 := by simp [blockWords]
  have hp : ∀ j, j < k → (schedule B)[j]! = (Nat.repeat scheduleStep (k - 16) (blockWords B))[j]! :=
    fun j hj => repeat_prefix _ _ _ _ (by omega) (by omega)
  have hk : (schedule B)[k]! = (Nat.repeat scheduleStep (k - 16 + 1) (blockWords B))[k]! :=
    repeat_prefix _ _ _ _ (by omega) (by omega)
  rw [hk, hp (k - 2) (by omega), hp (k - 7) (by omega), hp (k - 15) (by omega),
    hp (k - 16) (by omega), repeat_succ]
  have hl := repeat_length (blockWords B) (k - 16)
  generalize Nat.repeat scheduleStep (k - 16) (blockWords B) = R at hl ⊢
  have hk' : k = R.length := by omega
  subst hk'
  simp only [scheduleStep]
  exact app_right _ _

end

namespace H512
open Spec.SHA512

theorem app_left (l : List Word) (x : Word) (i : Nat) (h : i < l.length) :
    (l ++ [x])[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem app_right (l : List Word) (x : Word) : (l ++ [x])[l.length]! = x := by
  simp

theorem repeat_length (l : List Word) (n : Nat) :
    (Nat.repeat scheduleStep n l).length = l.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeat_succ, scheduleStep, ih]; omega

theorem repeat_prefix (l : List Word) (n m i : Nat) (h : i < l.length + n) (hm : n ≤ m) :
    (Nat.repeat scheduleStep m l)[i]! = (Nat.repeat scheduleStep n l)[i]! := by
  induction m with
  | zero => rw [show n = 0 by omega]
  | succ m ih =>
    by_cases hn : n = m + 1
    · rw [hn]
    · rw [← ih (by omega), repeat_succ]
      have hl := repeat_length l m
      generalize Nat.repeat scheduleStep m l = R at hl ⊢
      simp only [scheduleStep]
      exact app_left _ _ _ (by omega)

theorem schedule_lt16 (B : Spec.Bytes) (k : Nat) (hk : k < 16) :
    (schedule B)[k]! = word B (8 * k) := by
  rw [schedule, repeat_prefix _ 0 64 k (by simp [blockWords]; omega) (by omega)]
  simp [Nat.repeat, blockWords, hk]

theorem schedule_rec (B : Spec.Bytes) (k : Nat) (hk1 : 16 ≤ k) (hk2 : k < 80) :
    (schedule B)[k]! = ssig1 (schedule B)[k - 2]! + (schedule B)[k - 7]! +
      ssig0 (schedule B)[k - 15]! + (schedule B)[k - 16]! := by
  have hb : (blockWords B).length = 16 := by simp [blockWords]
  have hp : ∀ j, j < k → (schedule B)[j]! = (Nat.repeat scheduleStep (k - 16) (blockWords B))[j]! :=
    fun j hj => repeat_prefix _ _ _ _ (by omega) (by omega)
  have hk : (schedule B)[k]! = (Nat.repeat scheduleStep (k - 16 + 1) (blockWords B))[k]! :=
    repeat_prefix _ _ _ _ (by omega) (by omega)
  rw [hk, hp (k - 2) (by omega), hp (k - 7) (by omega), hp (k - 15) (by omega),
    hp (k - 16) (by omega), repeat_succ]
  have hl := repeat_length (blockWords B) (k - 16)
  generalize Nat.repeat scheduleStep (k - 16) (blockWords B) = R at hl ⊢
  have hk' : k = R.length := by omega
  subst hk'
  simp only [scheduleStep]
  exact app_right _ _

end H512

end slhdsa
