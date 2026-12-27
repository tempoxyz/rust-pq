import HarnessX86.Append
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

def update (m : Memory) (d ptr len a n : Nat) :=
  (copyMem m (ptr+len) a n).writeLE (d+16) 8 (len+n)

def changes (d origin : Nat) := [(d,d+24),(Arena.base+origin,cursor+8)]

theorem commit (b : Pending m d origin credit ptr cap off xs n) (p : 0 < n)
    (lo : bssEnd ≤ d) (eq : m1 = update m d ptr xs.length a n) :
    Held m1 d origin credit ptr cap off (xs ++ outBytes m a n) ∧
    MemFrame m m1 (changes d origin) := by
  have fit := b.fits
  have small := b.space
  obtain ⟨first,prior,high⟩ := b.vec.right b.pool (by omega)
  have bot := b.first
  have edge : cursor+8 ≤ bssEnd ∧ cursor < 2^47 ∧ 0x227da0+8 ≤ Arena.base := by decide
  let q := copyMem m (ptr+xs.length) a n
  have f : MemFrame m q [(ptr+xs.length,ptr+xs.length+n)] := copy_frame ..
  have h : MemFrame q m1 [(d+16,d+16+8)] := by rw [eq,update];exact memFrame_writeLE' ..
  have g := f.trans h (rs'' := [(d+16,d+24),(ptr+xs.length,ptr+xs.length+n)]) (by simp;intros;omega)
  have ps := b.pool.pass g (by simp;omega) (by simp;omega)
  have sz : (xs++outBytes m a n).length = xs.length+n := by rw [List.length_append,out_len]
  refine ⟨⟨⟨(g.readLE _ _ (by simp;omega)).trans b.vec.head,
      (g.readLE _ _ (by simp;omega)).trans b.vec.pointer,?_,?_,by rw [sz];exact fit,b.vec.addr,b.vec.prior⟩,
    ps,b.start,fun _ => bot,by rw [sz];exact small,b.cost⟩,g.mono (by simp [changes];intros;omega)⟩
  · rw [eq,update,readLE_writeLE_self,sz];omega
  · rw [sz,bytes_frame h _ _ (by simp;omega),out_join,bytes_frame f _ _ (by simp),b.vec.value]
    exact congrArg (xs ++ ·) (copy_out ..)

theorem Held.shift {after extra : Nat} (v : Held m d origin credit ptr cap off xs)
    (f : MemFrame m m1 rs) (hd : Outside d 24 rs) (buf : 0 < cap → Outside ptr xs.length rs)
    (p : Pool m1 after) (lo : off ≤ after) (hi : after ≤ off+extra) :
    Held m1 d origin (credit+extra) ptr cap after xs := by
  have := v.start
  have := v.cost
  have val : outBytes m1 ptr xs.length = xs := by
    by_cases h : 0 < cap
    · exact (bytes_frame f _ _ (buf h)).trans v.vec.value
    · have := v.vec.fits
      rw [List.eq_nil_of_length_eq_zero (by omega : xs.length=0)];rfl
  refine ⟨⟨(f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans v.vec.head,
    (f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans v.vec.pointer,
    (f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans v.vec.len,val,v.vec.fits,v.vec.addr,?_⟩,
    p,by omega,v.first,v.space,by omega⟩
  intro hc
  have := v.vec.prior hc
  omega

theorem Held.range (v : Held m d origin credit ptr cap off xs) (p : 0 < cap) :
    Arena.base+origin ≤ ptr ∧ ptr+xs.length ≤ Arena.base+off ∧ ptr+cap ≤ cursor := by
  have := v.vec.right v.pool p
  have := v.vec.fits
  have := v.first p
  omega

end Append
end HarnessX86.Process
