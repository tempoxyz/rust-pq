import HarnessX86.Encode
import HarnessX86.APrepare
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

/-- The words at the indicated start address, stored in host byte order.
The prefix may be shorter than the whole schedule being constructed. -/
def Bank {w : Nat} (m : Memory) (p : Nat) (ws : List (BitVec w)) : Prop :=
  ∀ i, i<ws.length → m.readLE (p+w/8*i) (w/8) = ws[i]!.toNat

variable {w : Nat} {ws : List (BitVec w)}

theorem Bank.pass (b : Bank m a ws) (f : MemFrame m m1 rs)
    (out : Outside a (w/8*ws.length) rs) : Bank m1 a ws := by
  intro i hi
  have := Nat.mul_le_mul_left (w/8) hi
  rw [Nat.mul_succ] at this
  rw [f.readLE _ _ (out.of_sub (by omega) (by omega)),b i hi]

theorem Bank.copy (b : Bank m a ws) (fit : w/8*ws.length≤len) :
    Bank (copyMem m d a len) d ws := by
  intro i hi
  have := Nat.mul_le_mul_left (w/8) hi
  rw [Nat.mul_succ] at this
  rw [copy_read _ _ _ _ _ _ (by omega),b i hi]

theorem Bank.append (b : Bank m a ws) (v : BitVec w) (sz : w=32 ∨ w=64) :
    Bank (m.writeLE (a+w/8*ws.length) (w/8) v.toNat) a (ws++[v]) := by
  intro i hi
  rw [getElem!_pos (ws++[v]) i hi]
  by_cases h : i<ws.length
  · have := Nat.mul_le_mul_left (w/8) h
    rw [Nat.mul_succ] at this
    rw [List.getElem_append_left h,readLE_writeLE_disjoint _ _ (by omega),b i h,getElem!_pos ws i h]
  · have e : i=ws.length := by simp at hi;omega
    rw [List.getElem_concat_length e hi,e,readLE_writeLE_self,Nat.mod_eq_of_lt]
    rcases sz with rfl|rfl <;> exact v.isLt

theorem bang (m : Memory) (a n i : Nat) (hi : i<n) : (outBytes m a n)[i]! = m.bytes (a+i) := by
  rw [getElem!_pos _ _ (by rw [out_len];omega),out_get _ _ _ _ hi]

theorem appendNat {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem rev_read (m : Memory) (a k : Nat) :
    revBytesNat (k+1) (m.readLE a (k+1)) =
      (m.bytes a).toNat*256^k + revBytesNat k (m.readLE (a+1) k) := by
  have := (m.bytes a).isLt
  rw [revBytesNat,Nat.add_comm k 1,readLE_add _ _ 1 k,readLE_one]
  congr 2 <;> omega

theorem word32 (m : Memory) (a i n : Nat) (ok : i+4≤n) :
    (Spec.SHA256.word (outBytes m a n) i).toNat=revBytesNat 4 (m.readLE (a+i) 4) := by
  unfold Spec.SHA256.word
  simp only [bang _ _ _ _ (by omega : i<n),bang _ _ _ _ (by omega : i+1<n),bang _ _ _ _ (by omega : i+2<n),bang _ _ _ _ (by omega : i+3<n),
    appendNat]
  rw [rev_read _ _ 3]
  rw [rev_read _ _ 2]
  rw [rev_read _ _ 1]
  rw [rev_read _ _ 0]
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.reducePow,revBytesNat]
  omega

theorem block32 (m : Memory) (a i : Nat) (hi : i<16) :
    ((Spec.SHA256.blockWords (outBytes m a 64))[i]!).toNat=
      revBytesNat 4 (m.readLE (a+4*i) 4) := by
  rw [Spec.SHA256.blockWords,getElem!_pos _ _ (by simp;omega),List.getElem_map,List.getElem_range,
    word32 _ _ _ _ (by omega)]

theorem word64 (m : Memory) (a i n : Nat) (ok : i+8≤n) :
    (Spec.SHA512.word (outBytes m a n) i).toNat=revBytesNat 8 (m.readLE (a+i) 8) := by
  unfold Spec.SHA512.word
  simp only [bang _ _ _ _ (by omega : i<n),bang _ _ _ _ (by omega : i+1<n),bang _ _ _ _ (by omega : i+2<n),bang _ _ _ _ (by omega : i+3<n),bang _ _ _ _ (by omega : i+4<n),bang _ _ _ _ (by omega : i+5<n),bang _ _ _ _ (by omega : i+6<n),bang _ _ _ _ (by omega : i+7<n),
    appendNat]
  rw [rev_read _ _ 7]
  rw [rev_read _ _ 6]
  rw [rev_read _ _ 5]
  rw [rev_read _ _ 4]
  rw [rev_read _ _ 3]
  rw [rev_read _ _ 2]
  rw [rev_read _ _ 1]
  rw [rev_read _ _ 0]
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.reducePow,revBytesNat]
  omega

theorem block64 (m : Memory) (a i : Nat) (hi : i<16) :
    ((Spec.SHA512.blockWords (outBytes m a 128))[i]!).toNat=
      revBytesNat 8 (m.readLE (a+8*i) 8) := by
  rw [Spec.SHA512.blockWords,getElem!_pos _ _ (by simp;omega),List.getElem_map,List.getElem_range,
    word64 _ _ _ _ (by omega)]

end Sha
end HarnessX86.Process
