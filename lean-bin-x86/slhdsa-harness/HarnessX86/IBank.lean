import HarnessX86.IBody
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}

def swaps (m : Memory) (a : Nat) (b x y : Span) :=
  let m := m.writeLE a 4 (revBytesNat 4 (b.get 0 4))
  let m := m.writeLE (a+4) 4 (revBytesNat 4 (b.get 4 4))
  let m := m.writeLE (a+8) 16 (pack4 (b.get 8 16))
  let m := m.writeLE (a+24) 4 (revBytesNat 4 (x.get 2 4))
  let m := m.writeLE (a+28) 4 (revBytesNat 4 (x.get 6 4))
  let m := m.writeLE (a+32) 4 (revBytesNat 4 (x.get 10 4))
  let m := m.writeLE (a+36) 4 (revBytesNat 4 (blend x y))
  let m := m.writeLE (a+40) 4 (revBytesNat 4 (y.get 2 4))
  let m := m.writeLE (a+44) 4 (revBytesNat 4 (y.get 6 4))
  let m := m.writeLE (a+48) 4 (revBytesNat 4 (y.get 10 4))
  let m := m.writeLE (a+52) 4 (revBytesNat 4 (ending y))
  let m := m.writeLE (a+56) 8 0x3b000000000
  m

theorem bank (m : Memory) (a : Nat) (b x y : Span) :
    MemFrame m (swaps m a b x y) [(a,a+64)] ∧
    Bank (swaps m a b x y) a (Spec.SHA256.blockWords (stream b x y)) := by
  unfold swaps
  constructor
  · iterate 12 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  apply W32.of_swaps
  rw [out_join _ a 56 8,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 52 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 48 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 44 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 40 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 36 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 32 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 28 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 24 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 8 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ a 4 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_store,stream]
  have trail : W32.swaps final8 2=leBytes 0x3b000000000 8 := by decide +kernel
  rw [W32.swaps_join _ _ 14 2 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 13 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 12 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 11 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 10 1 (by simp [Span.part_len,leBytes])]
  rw [W32.swaps_join _ _ 9 1 (by simp [Span.part_len])]
  rw [W32.swaps_join _ _ 8 1 (by simp [Span.part_len])]
  rw [W32.swaps_join _ _ 7 1 (by simp [Span.part_len])]
  rw [W32.swaps_join _ _ 6 1 (by simp [Span.part_len])]
  rw [W32.swaps_join _ _ 2 4 (by simp [Span.part_len])]
  rw [W32.swaps_join _ _ 1 1 (by simp [Span.part_len])]
  rw [trail,Portable.swap4 _ (blend_lt _ _),Portable.swap4 _ (ending_lt _)]
  simp only [Span.part,Span.get,W32.swap_four,W32.swap_one]

end Sha.SmallPair
end HarnessX86.Process
