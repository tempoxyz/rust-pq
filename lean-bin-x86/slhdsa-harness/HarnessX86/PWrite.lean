import HarnessX86.PInner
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

def store16 (m : Memory) (d : Nat) (b x : Span) (tag : Nat) :=
  let m := m.writeLE (d+16) 4 (front b tag)
  let m := m.writeLE (d+20) 4 (middle x tag)
  let m := m.writeLE (d+24) 4 (x.get 2 4)
  let m := m.writeLE (d+28) 4 (x.get 6 4)
  let m := m.writeLE (d+32) 4 (x.get 10 4)
  let m := m.writeLE (d+36) 4 (rear b x 16)
  m

theorem store16_ok (m : Memory) (d : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32)
    (same : outBytes m d 64=b.value 64) :
    MemFrame m (store16 m d b x tag) [(d,d+64)] ∧
    outBytes (store16 m d b x tag) d 64=shape 16 b x tag := by
  unfold store16
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have fst : outBytes m d 16=b.part 0 16 := by
    have f := congrArg (List.take 16) same
    rwa [← out_take _ _ 16 64 (by decide),Span.value,Span.part,← out_take _ _ 16 64 (by decide)] at f
  have lst : outBytes m (d+40) 24=b.part 40 24 := by
    have f := congrArg (List.drop 40) same
    rw [← out_drop _ _ _ 64 (by decide),Span.value,Span.part,← out_drop _ _ _ 64 (by decide)] at f
    exact f
  rw [shape_eq _ _ _ _ (by decide) (by decide) ht,out_join _ d 40 24]
  have hmid : x.part 2 (16-4) = x.part 2 4 ++ x.part 6 4 ++ x.part 10 4 := by
    rw [x.join 2 8 4,x.join 2 4 4]
  rw [hmid]
  conv =>
    lhs
    rhs
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [lst]
  rw [out_join _ d 36 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 32 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 28 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 24 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 20 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 16 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [fst]
  simp only [Span.bytes,List.append_assoc,Nat.reduceSub,Nat.reduceAdd]


def store24 (m : Memory) (d : Nat) (b x : Span) (tag : Nat) :=
  let m := m.writeLE (d+16) 4 (front b tag)
  let m := m.writeLE (d+20) 4 (middle x tag)
  let m := m.writeLE (d+24) 4 (x.get 2 4)
  let m := m.writeLE (d+28) 4 (x.get 6 4)
  let m := m.writeLE (d+32) 4 (x.get 10 4)
  let m := m.writeLE (d+36) 4 (x.get 14 4)
  let m := m.writeLE (d+40) 4 (x.get 18 4)
  let m := m.writeLE (d+44) 4 (rear b x 24)
  m

theorem store24_ok (m : Memory) (d : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32)
    (same : outBytes m d 64=b.value 64) :
    MemFrame m (store24 m d b x tag) [(d,d+64)] ∧
    outBytes (store24 m d b x tag) d 64=shape 24 b x tag := by
  unfold store24
  constructor
  · iterate 8 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have fst : outBytes m d 16=b.part 0 16 := by
    have f := congrArg (List.take 16) same
    rwa [← out_take _ _ 16 64 (by decide),Span.value,Span.part,← out_take _ _ 16 64 (by decide)] at f
  have lst : outBytes m (d+48) 16=b.part 48 16 := by
    have f := congrArg (List.drop 48) same
    rw [← out_drop _ _ _ 64 (by decide),Span.value,Span.part,← out_drop _ _ _ 64 (by decide)] at f
    exact f
  rw [shape_eq _ _ _ _ (by decide) (by decide) ht,out_join _ d 48 16]
  have hmid : x.part 2 (24-4) = x.part 2 4 ++ x.part 6 4 ++ x.part 10 4 ++ x.part 14 4 ++ x.part 18 4 := by
    rw [x.join 2 16 4,x.join 2 12 4,x.join 2 8 4,x.join 2 4 4]
  rw [hmid]
  conv =>
    lhs
    rhs
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [lst]
  rw [out_join _ d 44 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 40 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 36 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 32 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 28 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 24 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 20 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 16 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [fst]
  simp only [Span.bytes,List.append_assoc,Nat.reduceSub,Nat.reduceAdd]


def store32 (m : Memory) (d : Nat) (b x : Span) (tag : Nat) :=
  let m := m.writeLE (d+16) 4 (front b tag)
  let m := m.writeLE (d+20) 4 (middle x tag)
  let m := m.writeLE (d+24) 4 (x.get 2 4)
  let m := m.writeLE (d+28) 4 (x.get 6 4)
  let m := m.writeLE (d+32) 4 (x.get 10 4)
  let m := m.writeLE (d+36) 4 (x.get 14 4)
  let m := m.writeLE (d+40) 4 (x.get 18 4)
  let m := m.writeLE (d+44) 4 (x.get 22 4)
  let m := m.writeLE (d+48) 4 (x.get 26 4)
  let m := m.writeLE (d+52) 4 (rear b x 32)
  m

theorem store32_ok (m : Memory) (d : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32)
    (same : outBytes m d 64=b.value 64) :
    MemFrame m (store32 m d b x tag) [(d,d+64)] ∧
    outBytes (store32 m d b x tag) d 64=shape 32 b x tag := by
  unfold store32
  constructor
  · iterate 10 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have fst : outBytes m d 16=b.part 0 16 := by
    have f := congrArg (List.take 16) same
    rwa [← out_take _ _ 16 64 (by decide),Span.value,Span.part,← out_take _ _ 16 64 (by decide)] at f
  have lst : outBytes m (d+56) 8=b.part 56 8 := by
    have f := congrArg (List.drop 56) same
    rw [← out_drop _ _ _ 64 (by decide),Span.value,Span.part,← out_drop _ _ _ 64 (by decide)] at f
    exact f
  rw [shape_eq _ _ _ _ (by decide) (by decide) ht,out_join _ d 56 8]
  have hmid : x.part 2 (32-4) = x.part 2 4 ++ x.part 6 4 ++ x.part 10 4 ++ x.part 14 4 ++ x.part 18 4 ++ x.part 22 4 ++ x.part 26 4 := by
    rw [x.join 2 24 4,x.join 2 20 4,x.join 2 16 4,x.join 2 12 4,x.join 2 8 4,x.join 2 4 4]
  rw [hmid]
  conv =>
    lhs
    rhs
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [lst]
  rw [out_join _ d 52 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 48 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 44 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 40 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 36 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 32 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 28 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 24 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 20 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 16 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [fst]
  simp only [Span.bytes,List.append_assoc,Nat.reduceSub,Nat.reduceAdd]

end Sha.Portable
end HarnessX86.Process
