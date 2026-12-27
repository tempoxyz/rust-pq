import HarnessX86.PStart
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}

def hash (v : List Word) := v.flatMap (fun w => Spec.toByte w.toNat 4)

def wordBE (v : List Word) (i : Nat) := revBytesNat 4 v[i]!.toNat

theorem wordBE_lt (v : List Word) (i : Nat) : wordBE v i < 2^32 := rev_bound _ _

theorem hash_len (v : List Word) : (hash v).length=4*v.length := by
  induction v with
  | nil => rfl
  | cons w l ih =>
    change (Spec.toByte w.toNat 4 ++ hash l).length=_
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [Spec.toByte,Nat.add_comm]

theorem hash_prefix (v : List Word) (i : Nat) (h : i<v.length) :
    (hash v).take (4*(i+1))=(hash v).take (4*i)++leBytes (wordBE v i) 4 := by
  have eq : v=v.take i ++ v[i]! :: v.drop (i+1) := by
    rw [getElem!_pos v i h,← List.drop_eq_getElem_cons h,List.take_append_drop]
  have e := congrArg hash eq
  rw [show hash (v.take i ++ v[i]! :: v.drop (i+1)) =
      hash (v.take i)++(Spec.toByte v[i]!.toNat 4++hash (v.drop (i+1))) by simp [hash]] at e
  have hi : (hash (v.take i)).length=4*i := by rw [hash_len,List.length_take,Nat.min_eq_left (by omega)]
  have hx : (hash (v.take i)++Spec.toByte v[i]!.toNat 4).length=4*(i+1) := by
    rw [List.length_append,hi,Nat.mul_succ];simp [Spec.toByte]
  rw [e,← hi,List.take_left,← List.append_assoc,← hx,List.take_left,wordBE,leBytes_rev]

def emit (m : Memory) (p : Nat) (v : List Word) : Nat → Memory
  | 0 => m
  | j+1 => (emit m p v j).writeLE (p+4*j) 4 (wordBE v j)

theorem emit_frame (m : Memory) (p : Nat) (v : List Word) (k : Nat) :
    MemFrame m (emit m p v k) [(p,p+4*k)] := by
  induction k with
  | zero => exact MemFrame.refl _ _
  | succ k ih =>
    rw [emit]
    exact memFrame_write_in (ih.mono (by simp;intros;omega)) _ _ _ (by simp;intros;omega)

theorem emit_out (m : Memory) (p : Nat) (v : List Word) (k : Nat) (h : k≤v.length) :
    outBytes (emit m p v k) p (4*k) = (hash v).take (4*k) := by
  induction k with
  | zero => simp [outBytes]
  | succ k ih =>
    rw [hash_prefix _ _ h,Nat.mul_succ,out_join,emit,out_store,
      out_stable _ _ _ _ _ _ (by omega),ih (by omega)]

theorem emit_get (m : Memory) (p : Nat) (v : List Word) (k j : Nat) (h : j<k) :
    (emit m p v k).readLE (p+4*j) 4=wordBE v j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : j=k
    · subst j
      rw [emit,readLE_writeLE_self,Nat.mod_eq_of_lt (wordBE_lt _ _)]
    rw [emit,readLE_writeLE_disjoint _ _ (by omega),ih (by omega)]

def Code.lastD (c : Code) := if c.n=16 then 7 else if c.n=24 then 3 else 1
def Code.post (c : Code) := if c.n=16 then 0x20a8b7 else if c.n=24 then 0x210ca1 else 0x217453

end Sha.Portable
end HarnessX86.Process
