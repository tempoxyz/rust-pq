import HarnessX86.WordCopy
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


open Janus.Arm64 (elem)

theorem writeMod (m : Memory) (a n x : Nat) :
    m.writeLE a n (x % 256^n) = m.writeLE a n x := by
  rw [← emitLE_ok,← emitLE_ok]
  suffices ∀ k : Nat, k ≤ n → emitLE m a (x%256^n) k = emitLE m a x k from this n (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _;rfl
  | succ k ih =>
    intro hi
    have eq : elem (x%256^n) 8 k = elem x 8 k := by
      rw [show 256^n = 2^(8*n) by rw [Nat.pow_mul]]
      exact Janus.Tactic.elem_mod_two_pow (by omega)
    rw [emitLE,emitLE,ih (by omega),eq]

def wordBytes (m : Memory) (d x : Nat) : Memory :=
  let m1 := m.writeLE d 2 (x%65536)
  let m2 := m1.writeLE (d+2) 1 (s32 x 16)
  let m3 := m2.writeLE (d+3) 1 (s32 x 24)
  let m4 := m3.writeLE (d+4) 1 (s64 x 32)
  let m5 := m4.writeLE (d+5) 1 (s64 x 40)
  let m6 := m5.writeLE (d+6) 1 (s64 x 48)
  m6.writeLE (d+7) 1 (s64 x 56)

theorem wordBytes_ok (m : Memory) (d x : Nat) : wordBytes m d x = m.writeLE d 8 x := by
  rw [← emitLE_ok]
  unfold wordBytes
  simp only [show s32 x 16 = elem x 8 2 from s32_eq x 2 (by decide),
    show s32 x 24 = elem x 8 3 from s32_eq x 3 (by decide),
    show s64 x 32 = elem x 8 4 from s64_eq x 4 (by decide),
    show s64 x 40 = elem x 8 5 from s64_eq x 5 (by decide),
    show s64 x 48 = elem x 8 6 from s64_eq x 6 (by decide),
    show s64 x 56 = elem x 8 7 from s64_eq x 7 (by decide)]
  rw [show (65536 : Nat) = 256^2 from rfl,writeMod,← emitLE_ok m d x 2]
  rfl


theorem wordBytesPair (m : Memory) (d p : Nat) (sep : d+16 ≤ p ∨ p+16 ≤ d) :
    wordBytes (wordBytes m d (m.readLE p 8)) (d+8) (m.readLE (p+8) 8) = copyMem m d p 16 := by
  rw [wordBytes_ok,wordBytes_ok]
  rw [show m.readLE (p+8) 8 = (m.writeLE d 8 (m.readLE p 8)).readLE (p+8) 8 by
    rw [readLE_writeLE_disjoint _ _ (by omega)]]
  rw [move_one,move_one,copyMore _ _ _ _ _ (by omega)]

end HarnessX86.Process
