import HarnessX86.Vector
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Append
open Arena
variable {m m1 m2 : Memory} {sp d origin credit ptr cap off n a len ret : Nat}
  {s t u : State} {rs : List (Nat × Nat)} {xs ys : Bytes}

/-- Accounting for a signature buffer. Allocation doubles the capacity or
reserves exactly the required size, whichever is larger. The two-capacity
bound pays for all discarded copies too. Credit counts allocations by
nested calls (WOTS digits, authentication paths or whole XMSS signatures). -/
structure Held (m : Memory) (d origin credit ptr cap off : Nat) (xs : Bytes) : Prop where
  vec : Vec m d ptr cap off xs
  pool : Pool m off
  start : origin ≤ off
  first : 0 < cap → Arena.base+origin ≤ ptr
  space : cap ≤ 2*xs.length
  cost : off ≤ origin+credit+2*cap

structure Pending (m : Memory) (d origin credit ptr cap off : Nat) (xs : Bytes) (n : Nat) : Prop where
  vec : Vec m d ptr cap off xs
  pool : Pool m off
  start : origin ≤ off
  first : Arena.base+origin ≤ ptr
  fits : xs.length+n ≤ cap
  space : cap ≤ 2*(xs.length+n)
  cost : off ≤ origin+credit+2*cap

theorem Held.empty (e : Pool m off) (a : m.readLE d 8 = 0) (b : m.readLE (d+8) 8 = 1)
    (c : m.readLE (d+16) 8 = 0) : Held m d off 0 1 0 off [] :=
  ⟨⟨a,b,c,by simp [outBytes],by simp,by decide,by omega⟩,e,by omega,by omega,by simp,by omega⟩

theorem Held.bound (b : Held m d origin credit ptr cap off xs) :
    off ≤ origin+credit+4*xs.length := by have := b.cost;have := b.space;omega

theorem Held.size (b : Held m d origin credit ptr cap off xs) : cap ≤ limit := by
  by_cases h : cap=0
  · omega
  obtain ⟨lo,_,hi⟩ := b.vec.right b.pool (by omega)
  have : Arena.base+limit=cursor := rfl
  omega

theorem Held.fast (b : Held m d origin credit ptr cap off xs) (p : 0 < n) (k : xs.length+n ≤ cap) :
    Pending m d origin credit ptr cap off xs n :=
  ⟨b.vec,b.pool,b.start,b.first (by omega),k,by have := b.space;omega,b.cost⟩

theorem Held.pass (b : Held m d origin credit ptr cap off xs) (f : MemFrame m m1 rs)
    (hd : Outside d 24 rs) (buf : 0 < cap → Outside ptr xs.length rs)
    (p : Pool m1 off) : Held m1 d origin credit ptr cap off xs := by
  have v : Vec m1 d ptr cap off xs := by
    by_cases h : 0 < cap
    · exact b.vec.frame f hd (buf h)
    · have := b.vec.fits
      refine ⟨(f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans b.vec.head,
        (f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans b.vec.pointer,
        (f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans b.vec.len,?_,
        b.vec.fits,b.vec.addr,b.vec.prior⟩
      rw [List.eq_nil_of_length_eq_zero (by omega : xs.length=0)]
      rfl
  exact ⟨v,p,b.start,b.first,b.space,b.cost⟩

theorem Pending.pass (b : Pending m d origin credit ptr cap off xs n) (f : MemFrame m m1 rs)
    (hd : Outside d 24 rs) (buf : Outside ptr xs.length rs)
    (p : Pool m1 off) : Pending m1 d origin credit ptr cap off xs n :=
  ⟨b.vec.frame f hd buf,p,b.start,b.first,b.fits,b.space,b.cost⟩

def alloc (cap len n : Nat) := max (max (cap+cap) (len+n)) 8

def grown (sp d off : Nat) :=
  [(sp-120,sp),(d,d+16),(Arena.base+off,cursor+8)]

theorem resize (b : Held s.mem d origin credit ptr cap off xs)
    (need : cap < xs.length+n) (size : 8 ≤ n)
    (budget : origin+credit+4*(xs.length+n) ≤ limit)
    (pc : s.rip = 0x208a00#64) (h4 : s.regs 4 = BitVec.ofNat 64 (sp-8))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (arg : Method.reserve8.args s xs.length n)
    (lo : bssEnd+120 ≤ sp) (a : sp ≤ d) (top : d+24 ≤ 2^47)
    (hw : s.mem.accessible (sp-120) 120 true) (wd : s.mem.accessible d 24 true)
    (hr : ret < 2^47) (ra : s.mem.readLE (sp-8) 8 = ret) :
    let next := alloc cap xs.length n
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ MemFrame s.mem t.mem (grown sp d off) ∧
      Pending t.mem d origin credit (Arena.base+off) next (off+next) xs n := by
  intro next
  have eq : next = max (max (cap+cap) (xs.length+n)) 8 := rfl
  have cost := b.cost
  have start := b.start
  have e : off+next ≤ limit := by omega
  have : Arena.base+limit=cursor := rfl
  refine (Arena.grow s .reserve8 sp d ptr cap xs.length n off ret xs (Or.inr rfl)
    pc h4 h7 arg b.pool b.vec lo a top hw wd hr ra e).mono ?_
  rintro t ⟨t4,sv,p,f,v⟩
  exact ⟨t4,sv,f.mono (by simp [grown,updated];intros;omega),v,p,by omega,by omega,by omega,
    by omega,by omega⟩

end Append
end HarnessX86.Process
