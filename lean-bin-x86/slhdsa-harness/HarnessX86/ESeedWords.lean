import HarnessX86.ESeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

def words16 (m : Memory) (a d : Nat) :=
  let r := m.writeLE d 16 (pack4 (m.readLE a 16))
  let r := r.writeLE (d+16) 16 0
  let r := r.writeLE (d+32) 16 0
  let r := r.writeLE (d+48) 16 0
  r

theorem words16_frame (m : Memory) (a d : Nat) :
    MemFrame m (words16 m a d) [(d,d+64)] := by
  unfold words16
  iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem words16_bank (m : Memory) (a d : Nat) :
    Bank (words16 m a d) d (Spec.SHA256.blockWords (block (outBytes m a 16) 64 16)) := by
  apply W32.of_swaps
  unfold block words16
  rw [swaps_join _ _ 4 12 (by rw [out_len]),show 64-16=4*12 by decide,swaps_zero]
  rw [swap_four]
  rw [out_join _ d 48 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 32 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 16 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_store]
  simp only [List.append_assoc,leZero,List.replicate_append_replicate]


def words24 (m : Memory) (a d : Nat) :=
  let r := m.writeLE d 16 (pack4 (m.readLE a 16))
  let r := r.writeLE (d+16) 4 (revBytesNat 4 (m.readLE (a+16) 4))
  let r := r.writeLE (d+20) 4 (revBytesNat 4 (m.readLE (a+20) 4))
  let r := r.writeLE (d+24) 16 0
  let r := r.writeLE (d+40) 16 0
  let r := r.writeLE (d+56) 8 0
  r

theorem words24_frame (m : Memory) (a d : Nat) :
    MemFrame m (words24 m a d) [(d,d+64)] := by
  unfold words24
  iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem words24_bank (m : Memory) (a d : Nat) :
    Bank (words24 m a d) d (Spec.SHA256.blockWords (block (outBytes m a 24) 64 24)) := by
  apply W32.of_swaps
  unfold block words24
  rw [swaps_join _ _ 6 10 (by rw [out_len]),show 64-24=4*10 by decide,swaps_zero]
  rw [out_join m a 20 4,out_join m a 16 4,swaps_join _ _ 5 1 (by simp [out_len]),
    swaps_join _ _ 4 1 (by rw [out_len]),swap_four,swap_one,swap_one]
  rw [out_join _ d 56 8,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 40 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 24 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 20 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 16 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_store]
  simp only [List.append_assoc,leZero,List.replicate_append_replicate]


def words32 (m : Memory) (a d : Nat) :=
  let r := m.writeLE d 16 (pack4 (m.readLE a 16))
  let r := r.writeLE (d+16) 16 (pack4 (m.readLE (a+16) 16))
  let r := r.writeLE (d+32) 16 0
  let r := r.writeLE (d+48) 16 0
  r

theorem words32_frame (m : Memory) (a d : Nat) :
    MemFrame m (words32 m a d) [(d,d+64)] := by
  unfold words32
  iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem words32_bank (m : Memory) (a d : Nat) :
    Bank (words32 m a d) d (Spec.SHA256.blockWords (block (outBytes m a 32) 64 32)) := by
  apply W32.of_swaps
  unfold block words32
  rw [swaps_join _ _ 8 8 (by rw [out_len]),show 64-32=4*8 by decide,swaps_zero]
  rw [out_join m a 16 16,swaps_join _ _ 4 4 (by rw [out_len]),swap_four,swap_four]
  rw [out_join _ d 48 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 32 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 16 16,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_store]
  simp only [List.append_assoc,leZero,List.replicate_append_replicate]

end Sha.Seed
end HarnessX86.Process
