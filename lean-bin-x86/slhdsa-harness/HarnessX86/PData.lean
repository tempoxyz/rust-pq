import HarnessX86.PLayout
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

/-- A mathematical snapshot of a slice. It need not stay live: the inner
loop keeps the current value in registers across each compression. -/
structure Span where
  mem : Memory
  ptr : Nat

def Span.get (x : Span) (off n : Nat) := x.mem.readLE (x.ptr+off) n
def Span.part (x : Span) (off n : Nat) := outBytes x.mem (x.ptr+off) n
def Span.value (x : Span) (n : Nat) := x.part 0 n

variable {x y : Span}

theorem Span.bound (x : Span) (p k : Nat) : x.get p k < 256^k := readLE_lt _ _ _
theorem Span.bound2 (x : Span) (p : Nat) : x.get p 2 < 65536 := x.bound _ _
theorem Span.bound4 (x : Span) (p : Nat) : x.get p 4 < 4294967296 := x.bound _ _
theorem Span.bound16 (x : Span) (p : Nat) : x.get p 16 < 2^128 := x.bound _ _
theorem Span.part_len (x : Span) (p k : Nat) : (x.part p k).length=k := out_len _ _ _
theorem Span.value_len (x : Span) (k : Nat) : (x.value k).length=k := out_len _ _ _
theorem Span.join (x : Span) (p k i : Nat) :
    x.part p (k+i)=x.part p k++x.part (p+k) i := by
  unfold part
  rw [out_join,Nat.add_assoc]

theorem Span.pair (x : Span) (p : Nat) :
    x.get p 4 = x.get p 2+65536*x.get (p+2) 2 := by
  unfold get
  rw [readLE_add _ _ 2 2,Nat.add_assoc]

theorem Span.bytes (x : Span) (p n : Nat) :
    leBytes (x.get p n) n=x.part p n := out_read _ _ _

theorem lePair (x y : Nat) (hx : x < 65536) (hy : y < 65536) :
    leBytes (x+65536*y) 4=leBytes x 2++leBytes y 2 := by
  let m : Memory := ⟨fun _ => 0#8,[]⟩
  rw [← out_store m 0,out_join _ 0 2 2,← out_read _ 0,← out_read _ (0+2),
    Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),
    Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
  congr 2 <;> omega

def front (b : Span) (tag : Nat) := b.get 16 2+65536*(tag%65536)
def middle (x : Span) (tag : Nat) := tag/65536+65536*x.get 0 2
def rear (b x : Span) (n : Nat) := x.get (n-2) 2+65536*b.get (22+n) 2

theorem front_lt (b : Span) (tag : Nat) : front b tag < 2^32 := by
  unfold front;have := b.bound2 16;omega
theorem middle_lt (x : Span) (ht : tag<2^32) : middle x tag < 2^32 := by
  unfold middle;have := x.bound2 0;omega
theorem rear_lt (b x : Span) (n : Nat) : rear b x n < 2^32 := by
  unfold rear;have := x.bound2 (n-2);have := b.bound2 (22+n);omega

/-- Tag is in little-endian register order. -/
def shape (n : Nat) (b x : Span) (tag : Nat) :=
  b.part 0 18 ++ leBytes tag 4 ++ x.value n ++ b.part (22+n) (42-n)

theorem shape_eq (n : Nat) (b x : Span) (tag : Nat) (lo : 4≤n) (hi : n≤40) (ht : tag<2^32) :
    shape n b x tag =
      b.part 0 16 ++ leBytes (front b tag) 4 ++ leBytes (middle x tag) 4 ++
      x.part 2 (n-4) ++ leBytes (rear b x n) 4 ++ b.part (24+n) (40-n) := by
  have t : leBytes tag 4 = leBytes (tag%65536) 2 ++ leBytes (tag/65536) 2 := by
    rw [← lePair _ _ (by omega) (by omega),Nat.mod_add_div]
  rw [shape,t,front,middle,rear,lePair _ _ (b.bound2 _) (by omega),
    lePair _ _ (by omega) (x.bound2 _),lePair _ _ (x.bound2 _) (b.bound2 _),
    Span.bytes,Span.bytes,Span.bytes,Span.bytes,b.join 0 16 2]
  have split : x.value n = x.part 0 2 ++ (x.part 2 (n-4) ++ x.part (n-2) 2) := by
    rw [show n-2=2+(n-4) by omega,← Span.join]
    change _ = x.part 0 2 ++ x.part (0+2) _
    rw [← Span.join,show 2+(n-4+2)=n by omega];rfl
  rw [split,show 42-n=2+(40-n) by omega,Span.join b (22+n) 2 (40-n),show 22+n+2=24+n by omega]
  simp only [List.append_assoc,Nat.zero_add]

theorem swap4 (x : Nat) (h : x<2^32) :
    W32.swaps (leBytes x 4) 1=leBytes (revBytesNat 4 x) 4 := by
  let m : Memory := ⟨fun _ => 0#8,[]⟩
  rw [← out_store m 0,W32.swap_one,readLE_writeLE_self,Nat.mod_eq_of_lt h]

theorem swap16 (x : Span) (j : Nat) :
    W32.swaps (x.part j 16) 4=leBytes (pack4 (x.get j 16)) 16 := W32.swap_four _ _

end Sha.Portable
end HarnessX86.Process
