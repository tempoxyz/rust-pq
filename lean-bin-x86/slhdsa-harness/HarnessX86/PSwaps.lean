import HarnessX86.PData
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

theorem parts16 (b x : Span) (tag : Nat) (ht : tag<2^32) :
    shape 16 b x tag =
      b.part 0 16 ++
      leBytes (front b tag) 4 ++
      leBytes (middle x tag) 4 ++
      x.part 2 4 ++
      x.part 6 4 ++
      x.part 10 4 ++
      leBytes (rear b x 16) 4 ++
      b.part 40 16 ++
      b.part 56 4 ++
      b.part 60 4 := by
  rw [shape_eq _ _ _ _ (by decide) (by decide) ht]
  simp only [Nat.reduceAdd,Nat.reduceSub]
  rw [x.join 2 4 8]
  simp only [Nat.reduceAdd]
  rw [x.join 6 4 4]
  simp only [Nat.reduceAdd]
  rw [b.join 40 16 8]
  simp only [Nat.reduceAdd]
  rw [b.join 56 4 4]
  simp only [Nat.reduceAdd]
  simp only [List.append_assoc]

def swapped16 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) :=
  let m := m.writeLE p 16 (pack4 (b.get 0 16))
  let m := m.writeLE (p+16) 4 (revBytesNat 4 (front b tag))
  let m := m.writeLE (p+20) 4 (revBytesNat 4 (middle x tag))
  let m := m.writeLE (p+24) 4 (revBytesNat 4 (x.get 2 4))
  let m := m.writeLE (p+28) 4 (revBytesNat 4 (x.get 6 4))
  let m := m.writeLE (p+32) 4 (revBytesNat 4 (x.get 10 4))
  let m := m.writeLE (p+36) 4 (revBytesNat 4 (rear b x 16))
  let m := m.writeLE (p+40) 16 (pack4 (b.get 40 16))
  let m := m.writeLE (p+56) 4 (revBytesNat 4 (b.get 56 4))
  let m := m.writeLE (p+60) 4 (revBytesNat 4 (b.get 60 4))
  m

theorem swapFrame16 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) :
    MemFrame m (swapped16 m p b x tag) [(p,p+64)] := by
  unfold swapped16
  iterate 10 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem swapOk16 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32) :
    Bank (swapped16 m p b x tag) p (Spec.SHA256.blockWords (shape 16 b x tag)) := by
  apply W32.of_swaps
  rw [parts16 b x tag ht]
  unfold swapped16
  rw [out_join _ p 60 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 56 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 40 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 36 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 32 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 28 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 24 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 20 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 16 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_store]
  rw [W32.swaps_join _ _ 15 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 14 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 10 4 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 9 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 8 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 7 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 6 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 5 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 4 1 (by simp [Span.part_len])]
  rw [swap16,swap4 _ (front_lt _ _),swap4 _ (middle_lt _ ht),swap4 _ (rear_lt _ _ _)]
  simp only [Span.part,Span.get,W32.swap_four,W32.swap_one]


theorem parts24 (b x : Span) (tag : Nat) (ht : tag<2^32) :
    shape 24 b x tag =
      b.part 0 16 ++
      leBytes (front b tag) 4 ++
      leBytes (middle x tag) 4 ++
      x.part 2 16 ++
      x.part 18 4 ++
      leBytes (rear b x 24) 4 ++
      b.part 48 16 := by
  rw [shape_eq _ _ _ _ (by decide) (by decide) ht]
  simp only [Nat.reduceAdd,Nat.reduceSub]
  rw [x.join 2 16 4]
  simp only [Nat.reduceAdd]
  simp only [List.append_assoc]

def swapped24 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) :=
  let m := m.writeLE p 16 (pack4 (b.get 0 16))
  let m := m.writeLE (p+16) 4 (revBytesNat 4 (front b tag))
  let m := m.writeLE (p+20) 4 (revBytesNat 4 (middle x tag))
  let m := m.writeLE (p+24) 16 (pack4 (x.get 2 16))
  let m := m.writeLE (p+40) 4 (revBytesNat 4 (x.get 18 4))
  let m := m.writeLE (p+44) 4 (revBytesNat 4 (rear b x 24))
  let m := m.writeLE (p+48) 16 (pack4 (b.get 48 16))
  m

theorem swapFrame24 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) :
    MemFrame m (swapped24 m p b x tag) [(p,p+64)] := by
  unfold swapped24
  iterate 7 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem swapOk24 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32) :
    Bank (swapped24 m p b x tag) p (Spec.SHA256.blockWords (shape 24 b x tag)) := by
  apply W32.of_swaps
  rw [parts24 b x tag ht]
  unfold swapped24
  rw [out_join _ p 48 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 44 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 40 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 24 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 20 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 16 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_store]
  rw [W32.swaps_join _ _ 12 4 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 11 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 10 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 6 4 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 5 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 4 1 (by simp [Span.part_len])]
  rw [swap16,swap4 _ (front_lt _ _),swap4 _ (middle_lt _ ht),swap4 _ (rear_lt _ _ _)]
  simp only [Span.part,Span.get,W32.swap_four,W32.swap_one]


theorem parts32 (b x : Span) (tag : Nat) (ht : tag<2^32) :
    shape 32 b x tag =
      b.part 0 16 ++
      leBytes (front b tag) 4 ++
      leBytes (middle x tag) 4 ++
      x.part 2 16 ++
      x.part 18 4 ++
      x.part 22 4 ++
      x.part 26 4 ++
      leBytes (rear b x 32) 4 ++
      b.part 56 4 ++
      b.part 60 4 := by
  rw [shape_eq _ _ _ _ (by decide) (by decide) ht]
  simp only [Nat.reduceAdd,Nat.reduceSub]
  rw [x.join 2 16 12]
  simp only [Nat.reduceAdd]
  rw [x.join 18 4 8]
  simp only [Nat.reduceAdd]
  rw [x.join 22 4 4]
  simp only [Nat.reduceAdd]
  rw [b.join 56 4 4]
  simp only [Nat.reduceAdd]
  simp only [List.append_assoc]

def swapped32 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) :=
  let m := m.writeLE p 16 (pack4 (b.get 0 16))
  let m := m.writeLE (p+16) 4 (revBytesNat 4 (front b tag))
  let m := m.writeLE (p+20) 4 (revBytesNat 4 (middle x tag))
  let m := m.writeLE (p+24) 16 (pack4 (x.get 2 16))
  let m := m.writeLE (p+40) 4 (revBytesNat 4 (x.get 18 4))
  let m := m.writeLE (p+44) 4 (revBytesNat 4 (x.get 22 4))
  let m := m.writeLE (p+48) 4 (revBytesNat 4 (x.get 26 4))
  let m := m.writeLE (p+52) 4 (revBytesNat 4 (rear b x 32))
  let m := m.writeLE (p+56) 4 (revBytesNat 4 (b.get 56 4))
  let m := m.writeLE (p+60) 4 (revBytesNat 4 (b.get 60 4))
  m

theorem swapFrame32 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) :
    MemFrame m (swapped32 m p b x tag) [(p,p+64)] := by
  unfold swapped32
  iterate 10 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem swapOk32 (m : Memory) (p : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32) :
    Bank (swapped32 m p b x tag) p (Spec.SHA256.blockWords (shape 32 b x tag)) := by
  apply W32.of_swaps
  rw [parts32 b x tag ht]
  unfold swapped32
  rw [out_join _ p 60 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 56 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 52 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 48 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 44 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 40 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 24 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 20 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ p 16 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_store]
  rw [W32.swaps_join _ _ 15 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 14 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 13 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 12 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 11 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 10 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 6 4 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 5 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 4 1 (by simp [Span.part_len])]
  rw [swap16,swap4 _ (front_lt _ _),swap4 _ (middle_lt _ ht),swap4 _ (rear_lt _ _ _)]
  simp only [Span.part,Span.get,W32.swap_four,W32.swap_one]

end Sha.Portable
end HarnessX86.Process
