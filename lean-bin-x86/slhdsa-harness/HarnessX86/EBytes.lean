import HarnessX86.DWords
import HarnessX86.Words
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

variable {w : Nat} {ws vs : List (BitVec w)} {b r : Nat}

def enc (ws : List (BitVec w)) := ws.flatMap (fun v => leBytes v.toNat (w/8))

theorem enc_append (ws vs : List (BitVec w)) : enc (ws++vs)=enc ws++enc vs := by
  simp [enc]

theorem enc_size (ws : List (BitVec w)) : (enc ws).length=w/8*ws.length := by
  induction ws with
  | nil => simp [enc]
  | cons v ws h =>
    change (leBytes v.toNat (w/8) ++ enc ws).length = _
    rw [List.length_append,h,List.length_cons,Nat.mul_succ,Nat.add_comm]
    simp [leBytes]

theorem leZero (k : Nat) : leBytes 0 k=List.replicate k 0#8 := by
  simp [leBytes,List.map_const']

theorem of_le (e : outBytes m a n = leBytes x n) (h : x<256^n) :
    m.readLE a n=x := by
  have q := out_read_eq (i:=0) (k:=n) (e.trans (out_store m a n x).symm) (by omega)
  simpa only [Nat.add_zero,readLE_writeLE_self,Nat.mod_eq_of_lt h] using q

theorem Bank.move (b : Bank m a ws) (e : outBytes m1 d n=outBytes m a n)
    (fit : w/8*ws.length≤n) : Bank m1 d ws := by
  intro i hi
  have t := Nat.mul_le_mul_left (w/8) hi
  rw [Nat.mul_succ] at t
  exact (out_read_eq (i:=w/8*i) (k:=w/8) e (by omega)).trans (b i hi)

theorem Bank.enc_eq (b : Bank m a ws) :
    outBytes m a (w/8*ws.length) = enc ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons v ws ih =>
    have h0 : m.readLE a (w/8)=v.toNat := b 0 (by simp)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,out_join,← out_read _ a,h0]
    change _ = leBytes v.toNat (w/8) ++ enc ws
    congr 1
    apply ih
    intro i hi
    rw [show a+w/8+w/8*i = a+w/8*(i+1) by rw [Nat.mul_succ];omega]
    exact b (i+1) (by simp;omega)

theorem Bank.of_enc (sz : w=32 ∨ w=64)
    (e : outBytes m a (w/8*ws.length)=enc ws) : Bank m a ws := by
  induction ws generalizing a with
  | nil => intro i hi;simp at hi
  | cons v ws ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,out_join] at e
    change _ = leBytes v.toNat (w/8) ++ enc ws at e
    obtain ⟨e1,e2⟩ := List.append_inj e (by simp [out_len,leBytes])
    intro i hi
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero]
      exact of_le e1 (by rcases sz with rfl|rfl <;> exact v.isLt)
    | succ i =>
      rw [show a+w/8*(i+1)=a+w/8+w/8*i by rw [Nat.mul_succ];omega]
      exact ih e2 i (by simp at hi;omega)

theorem Bank.out (b : Bank m a ws) (h : k=w/8*ws.length) : outBytes m a k=enc ws := by
  rw [h,b.enc_eq]

theorem Bank.load (sz : w=32 ∨ w=64) (h : k=w/8*ws.length)
    (e : outBytes m a k=enc ws) : Bank m a ws := Bank.of_enc sz (by rwa [← h])

theorem split_out (e : outBytes m a (n+k) = xs++ys) (h : xs.length=n) :
    outBytes m a n=xs ∧ outBytes m (a+n) k=ys :=
  List.append_inj ((out_join m a n k).symm.trans e) (by rw [out_len,h])

theorem suffix_out (e : outBytes m a (n+k)=xs++ys) (h : xs.length=n) :
    outBytes m (a+n) k=ys := (split_out e h).2

end Sha
end HarnessX86.Process
