import HarnessX86.OBuffer
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Buffer
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

def changed (d origin : Nat) := [(d+16,d+24),(Arena.base+origin,cursor+8)]

theorem commit (b : BufferAt m d origin ptr cap off xs n) (p : 0<n) (lo : bssEnd≤d)
    (f : MemFrame m m0 [(ptr+xs.length,ptr+xs.length+n)])
    (w : outBytes m0 (ptr+xs.length) n=ys) (eq : m1=m0.writeLE (d+16) 8 (xs.length+n)) :
    BufferAt m1 d origin ptr cap off (xs++ys) 0 ∧ MemFrame m m1 (changed d origin) := by
  have fit := b.fits
  have small := b.size
  obtain ⟨first,_,high⟩ := b.range (by omega)
  obtain ⟨bot,edge,hi,_⟩ := floor
  have h : MemFrame m0 m1 [(d+16,d+16+8)] := by rw [eq];exact memFrame_writeLE' ..
  have g := f.trans h (rs'' := [(d+16,d+24),(ptr+xs.length,ptr+xs.length+n)]) (by simp;intros;omega)
  have ps := b.pool.pass g (by simp;omega) (by simp;omega)
  have sz : (xs++ys).length=xs.length+n := by rw [←w,List.length_append,out_len]
  refine ⟨⟨⟨(g.readLE _ _ (by simp;omega)).trans b.vec.head,
    (g.readLE _ _ (by simp;omega)).trans b.vec.pointer,?_,?_,by rw [sz];exact fit,b.vec.addr,b.vec.prior⟩,
    ps,b.start,b.first,by rw [sz];exact fit,by rw [sz];exact small,b.cost⟩,g.mono (by simp [changed];intros;omega)⟩
  · rw [eq,readLE_writeLE_self,sz];omega
  · rw [sz,bytes_frame h _ _ (by simp;omega),out_join,bytes_frame f _ _ (by simp),b.vec.value,w]

theorem put (b : BufferAt m d origin ptr cap off xs n) (p : 0<n) (lo : bssEnd≤d) (v : Nat) :
    let t := (m.writeLE (ptr+xs.length) n v).writeLE (d+16) 8 (xs.length+n)
    BufferAt t d origin ptr cap off (xs++leBytes v n) 0 ∧ MemFrame m t (changed d origin) :=
  commit b p lo (memFrame_writeLE' _ _ _ _) (out_store ..) rfl

theorem zeros_one (b : BufferAt m d origin ptr cap off xs 1) (lo : bssEnd≤d) :
    let t := (m.writeLE (ptr+xs.length) 1 0).writeLE (d+16) 8 (xs.length+1)
    BufferAt t d origin ptr cap off (xs++[0#8]) 0 ∧ MemFrame m t (changed d origin) :=
  put b (by decide) lo 0

theorem append80 (b : BufferAt m d origin ptr cap off xs 1) (lo : bssEnd≤d) :
    let t := (m.writeLE (ptr+xs.length) 1 128).writeLE (d+16) 8 (xs.length+1)
    BufferAt t d origin ptr cap off (xs++[128#8]) 0 ∧ MemFrame m t (changed d origin) :=
  put b (by decide) lo 128

theorem BufferAt.rangeWrite (b : BufferAt m d origin ptr cap off xs n) (p : 0<n) :
    m.accessible (ptr+xs.length) n true := by
  have fit := b.fits
  have h := b.vec.right b.pool (by omega)
  exact b.pool.wr (by omega) (by omega)

end Sha.Buffer
end HarnessX86.Process
