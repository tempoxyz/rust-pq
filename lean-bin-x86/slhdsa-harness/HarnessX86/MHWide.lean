import HarnessX86.MHFront
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def Wide (q : Config) := q=c24 ∨ q=c32
theorem Wide.real (w : Wide q) : Real q := Or.inr w

def store24 (m : Memory) (z : Args) :=
  let t := m.writeLE (z.sp+64) 8 (m.readLE (z.a+16) 8)
  let t := t.writeLE (z.sp+48) 16 (m.readLE z.a 16)
  let t := t.writeLE (z.sp+88) 8 (m.readLE (z.pub+16) 8)
  let t := t.writeLE (z.sp+72) 16 (m.readLE z.pub 16)
  let t := t.writeLE (z.sp+96) 16 (m.readLE z.rt 16)
  let t := t.writeLE (z.sp+112) 8 (m.readLE (z.rt+16) 8)
  let t := t.writeLE (z.sp+120) 16 (m.readLE z.pm 16)
  let t := t.writeLE (z.sp+136) 16 (m.readLE (z.pm+16) 16)
  let t := t.writeLE (z.sp+152) 16 (m.readLE (z.pm+32) 16)
  t.writeLE (z.sp+168) 8 (m.readLE (z.pm+48) 8)

def store32 (m : Memory) (z : Args) :=
  let t := m.writeLE (z.sp+64) 16 (m.readLE (z.a+16) 16)
  let t := t.writeLE (z.sp+48) 16 (m.readLE z.a 16)
  let t := t.writeLE (z.sp+96) 16 (m.readLE (z.pub+16) 16)
  let t := t.writeLE (z.sp+80) 16 (m.readLE z.pub 16)
  let t := t.writeLE (z.sp+112) 16 (m.readLE z.rt 16)
  let t := t.writeLE (z.sp+128) 16 (m.readLE (z.rt+16) 16)
  let t := t.writeLE (z.sp+144) 16 (m.readLE z.pm 16)
  t.writeLE (z.sp+160) 16 (m.readLE (z.pm+16) 16)

def pack (q : Config) (m : Memory) (z : Args) :=
  if q.n=24 then store24 m z else store32 m z

theorem pack24 (e : Env c24 z m) (h : c24.cut≤z.len) :
    MemFrame m (store24 m z) [(z.sp+48,z.sp+176)] ∧
    outBytes (store24 m z) (z.sp+48) 128=z.front c24 := by
  constructor
  · unfold store24
    iterate 10 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  rw [Args.front,Args.triple,Args.part,← e.rand.val,← e.pub.val,← e.root.val,← (e.msg.slice h).1]
  simp only [c24]
  rw [out_join _ (z.sp+48) 120 8,
      out_join _ (z.sp+48) 104 16,
      out_join _ (z.sp+48) 88 16,
      out_join _ (z.sp+48) 72 16,
      out_join _ (z.sp+48) 64 8,
      out_join _ (z.sp+48) 48 16,
      out_join _ (z.sp+48) 40 8,
      out_join _ (z.sp+48) 24 16,
      out_join _ (z.sp+48) 16 8,
      out_join m z.a 16 8,out_join m z.pub 16 8,out_join m z.rt 16 8,
      out_join m z.pm 48 8,out_join m z.pm 32 16,out_join m z.pm 16 16]
  unfold store24
  simp (disch:=omega) only [Nat.add_assoc,Nat.reduceAdd,out_stable,out_store,out_read,List.append_assoc]

theorem pack32 (e : Env c32 z m) (h : c32.cut≤z.len) :
    MemFrame m (store32 m z) [(z.sp+48,z.sp+176)] ∧
    outBytes (store32 m z) (z.sp+48) 128=z.front c32 := by
  constructor
  · unfold store32
    iterate 8 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  rw [Args.front,Args.triple,Args.part,← e.rand.val,← e.pub.val,← e.root.val,← (e.msg.slice h).1]
  simp only [c32]
  rw [out_join _ (z.sp+48) 112 16,
      out_join _ (z.sp+48) 96 16,
      out_join _ (z.sp+48) 80 16,
      out_join _ (z.sp+48) 64 16,
      out_join _ (z.sp+48) 48 16,
      out_join _ (z.sp+48) 32 16,
      out_join _ (z.sp+48) 16 16,
      out_join m z.a 16 16,out_join m z.pub 16 16,out_join m z.rt 16 16,
      out_join m z.pm 16 16]
  unfold store32
  simp (disch:=omega) only [Nat.add_assoc,Nat.reduceAdd,out_stable,out_store,out_read,List.append_assoc]

theorem pack_ok (w : Wide q) (e : Env q z m) (h : q.cut≤z.len) :
    MemFrame m (pack q m z) [(z.sp+48,z.sp+176)] ∧
    outBytes (pack q m z) (z.sp+48) 128=z.front q := by
  rcases w with rfl|rfl
  · exact pack24 e h
  · exact pack32 e h

def wback (q : Config) := if q.n=24 then 0x20e387 else 0x214a29


end Sha.Message
end HarnessX86.Process
