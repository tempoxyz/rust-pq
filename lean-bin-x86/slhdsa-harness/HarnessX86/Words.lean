import HarnessX86.Vector
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {m t : Memory} {base0 sp cap d p off n ptr next i a : Nat} {rs : List (Nat × Nat)} {ds : List Nat}

/-- Equality of arbitrary byte ranges transports little-endian word reads. -/
theorem out_read_eq {a b k : Nat} (e : outBytes m a n = outBytes t b n) (h : i+k ≤ n) :
    m.readLE (a+i) k = t.readLE (b+i) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have z : m.bytes (a+i) = t.bytes (b+i) := by
      have q := congrArg (fun bs : Bytes => bs[i]?) e
      simp [outBytes,show i < n by omega] at q
      exact q
    rw [readLE_succ,readLE_succ,z,Nat.add_assoc,Nat.add_assoc b i,ih (by omega)]

def Values (m : Memory) (p : Nat) (ds : List Nat) : Prop :=
  ∀ i (hi : i < ds.length), m.readLE (p+4*i) 4 = ds[i]

theorem Values.pass (h : Values m p ds) (f : MemFrame m t rs) (ho : Outside p (4*ds.length) rs) :
    Values t p ds := fun i hi => (f.readLE _ _ (ho.of_sub (by omega) (by omega))).trans (h i hi)

theorem Values.move (h : Values m p ds) (eq : outBytes t a n = outBytes m p n)
    (hi : 4*ds.length ≤ n) : Values t a ds := fun i hi' =>
  (out_read_eq (i:=4*i) (k:=4) eq (by omega)).trans (h i hi')

theorem Values.push (h : Values m p ds) (hk : i < 2^32) :
    Values (m.writeLE (p+4*ds.length) 4 i) p (ds ++ [i]) := by
  intro k hi
  by_cases lt : k < ds.length
  · rw [readLE_writeLE_disjoint _ _ (by omega),List.getElem_append_left lt,h k lt]
  · have eq : k = ds.length := by simp at hi;omega
    subst k
    rw [readLE_writeLE_self,Nat.mod_eq_of_lt hk,List.getElem_append_right (Nat.le_refl _)]
    simp

/-- The three vector fields are word capacity, address and word length.
The capacity, not the initialized length, determines the relocation size. -/
structure Words (m : Memory) (d p cap off : Nat) (ds : List Nat) : Prop where
  count : m.readLE d 8 = cap
  pointer : m.readLE (d+8) 8 = p
  len : m.readLE (d+16) 8 = ds.length
  values : Values m p ds
  fits : ds.length ≤ cap
  addr : p < 2^47
  prior : 0 < cap → base ≤ p ∧ p+4*cap ≤ base+off

theorem Words.right (v : Words m d p cap off ds) (e : Pool m off) (pos : 0 < cap) :
    base ≤ p ∧ p+4*cap ≤ base+off ∧ p+4*cap ≤ cursor := by
  have := e.free
  have a := v.prior pos
  have c : base+limit = cursor := rfl
  omega

theorem Words.pass (v : Words m d p cap off ds) (f : MemFrame m t rs)
    (a : Outside d 24 rs) (b : Outside p (4*ds.length) rs) : Words t d p cap off ds :=
  ⟨(f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.count,
    (f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.pointer,
    (f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.len,
    v.values.pass f b,v.fits,v.addr,v.prior⟩

theorem Words.later (v : Words m d p cap off ds) (h : off ≤ next) : Words m d p cap next ds :=
  ⟨v.count,v.pointer,v.len,v.values,v.fits,v.addr,fun hp => by have := v.prior hp;omega⟩

def pushWord (m : Memory) (d ptr len x : Nat) :=
  (m.writeLE (ptr+4*len) 4 x).writeLE (d+16) 8 (len+1)

theorem Words.push (v : Words m d p cap off ds) (pool : Pool m off) (lo : cursor ≤ d)
    (fit : ds.length < cap) (hi : i < 2^32) :
    Words (pushWord m d p ds.length i) d p cap off (ds++[i]) := by
  have b := v.right pool (by omega)
  have c : cursor < 2^64 := by decide
  refine ⟨?_,?_,?_,?_,by simp;omega,v.addr,v.prior⟩
  · unfold pushWord
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),v.count]
  · unfold pushWord
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),v.pointer]
  · unfold pushWord
    rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega),List.length_append];rfl
  · exact (v.values.push hi).pass (memFrame_writeLE' _ _ _ _) (by simp;omega)

end Arena
end HarnessX86.Process
