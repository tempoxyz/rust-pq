import HarnessX86.QPrefix
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

open Digest

def fill16 (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (tag : Nat := 5) :=
  let r := preFill m d ad i tag
  let r := r.writeLE (d+22) 16 (m.readLE a 16)
  let r := r.writeLE (d+38) 1 128
  let r := r.writeLE (d+39) 16 0
  let r := r.writeLE (d+54) 8 0
  r.writeLE (d+62) 2 12291

theorem fill16_ok (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (h : i<256) (tag : Nat := 5) :
    MemFrame m (fill16 m d a ad i tag) [(d,d+64)] ∧
    outBytes (fill16 m d a ad i tag) d 64=cell (tagged ad i tag) 16 (outBytes m a 16) := by
  obtain ⟨f,pf⟩ := preFill_ok m d ad i h tag
  unfold fill16
  constructor
  · iterate 5 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact f.mono (by simp;intros;omega)
  have tailEq : leBytes 128 1 ++ leBytes 0 15 ++ leBytes 0 8 ++ leBytes 12291 2=Digest.pad 16 := by decide +kernel
  rw [out_join _ d 62 2,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 54 8,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [cutZero _ d 39 16 (by decide)]
  rw [out_join _ d 38 1,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 22 16,out_store,out_stable _ _ _ _ _ _ (by omega),out_read,pf,cell,← tailEq]
  simp only [List.append_assoc]

def fill24 (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (tag : Nat := 5) :=
  let r := preFill m d ad i tag
  let r := r.writeLE (d+22) 16 (m.readLE a 16)
  let r := r.writeLE (d+38) 8 (m.readLE (a+16) 8)
  let r := r.writeLE (d+46) 1 128
  let r := r.writeLE (d+47) 8 0
  let r := r.writeLE (d+54) 8 0
  r.writeLE (d+62) 2 28675

theorem fill24_ok (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (h : i<256) (tag : Nat := 5) :
    MemFrame m (fill24 m d a ad i tag) [(d,d+64)] ∧
    outBytes (fill24 m d a ad i tag) d 64=cell (tagged ad i tag) 24 (outBytes m a 24) := by
  obtain ⟨f,pf⟩ := preFill_ok m d ad i h tag
  unfold fill24
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact f.mono (by simp;intros;omega)
  have tailEq : leBytes 128 1 ++ leBytes 0 7 ++ leBytes 0 8 ++ leBytes 28675 2=Digest.pad 24 := by decide +kernel
  rw [out_join _ d 62 2,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 54 8,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [cutZero _ d 47 8 (by decide)]
  rw [out_join _ d 46 1,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 38 8,out_store,out_stable _ _ _ _ _ _ (by omega),out_read]
  rw [out_join _ d 22 16,out_store,out_stable _ _ _ _ _ _ (by omega),out_read,pf,cell,← tailEq,out_join m a 16 8]
  simp only [List.append_assoc]

def fill32 (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (tag : Nat := 5) :=
  let r := preFill m d ad i tag
  let r := r.writeLE (d+22) 16 (m.readLE a 16)
  let r := r.writeLE (d+38) 16 (m.readLE (a+16) 16)
  let r := r.writeLE (d+54) 1 128
  let r := r.writeLE (d+55) 4 0
  let r := r.writeLE (d+58) 4 0
  r.writeLE (d+62) 2 45059

theorem fill32_ok (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (h : i<256) (tag : Nat := 5) :
    MemFrame m (fill32 m d a ad i tag) [(d,d+64)] ∧
    outBytes (fill32 m d a ad i tag) d 64=cell (tagged ad i tag) 32 (outBytes m a 32) := by
  obtain ⟨f,pf⟩ := preFill_ok m d ad i h tag
  unfold fill32
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact f.mono (by simp;intros;omega)
  have tailEq : leBytes 128 1 ++ leBytes 0 3 ++ leBytes 0 4 ++ leBytes 45059 2=Digest.pad 32 := by decide +kernel
  rw [out_join _ d 62 2,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 58 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [cutZero _ d 55 4 (by decide)]
  rw [out_join _ d 54 1,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 38 16,out_store,out_stable _ _ _ _ _ _ (by omega),out_read]
  rw [out_join _ d 22 16,out_store,out_stable _ _ _ _ _ _ (by omega),out_read,pf,cell,← tailEq,out_join m a 16 16]
  simp only [List.append_assoc]

def fillBlock (q : Variant) (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (tag : Nat := 5) :=
  if q.n=16 then fill16 m d a ad i tag else if q.n=24 then fill24 m d a ad i tag else fill32 m d a ad i tag

theorem filled (h : Known q) (m : Memory) (d a : Nat) (ad : Spec.Adrs) (i : Nat) (hi : i<q.l) (tag : Nat := 5) :
    MemFrame m (fillBlock q m d a ad i tag) [(d,d+64)] ∧
    outBytes (fillBlock q m d a ad i tag) d 64=cell (tagged ad i tag) q.n (outBytes m a q.n) := by
  have lt : i<256 := by have := h.shape.cap;omega
  rcases h with rfl|rfl|rfl
  · exact fill16_ok _ _ _ _ _ lt tag
  · exact fill24_ok _ _ _ _ _ lt tag
  · exact fill32_ok _ _ _ _ _ lt tag

end Sha.Keys
end HarnessX86.Process
