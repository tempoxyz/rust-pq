import HarnessX86.DRoundLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

namespace W32
open Spec.SHA256 (Word round schedule compress)
abbrev Vector := Spec.SHA256.State

def beginState (vs : List Word) : Vector :=
  (vs[0]!,vs[1]!,vs[2]!,vs[3]!,vs[4]!,vs[5]!,vs[6]!,vs[7]!)

def asList (z : Vector) : List Word :=
  [z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2]

def feed (v : List Word) (z : Vector) : List Word :=
  [v[0]!+z.1,
   v[1]!+z.2.1,
   v[2]!+z.2.2.1,
   v[3]!+z.2.2.2.1,
   v[4]!+z.2.2.2.2.1,
   v[5]!+z.2.2.2.2.2.1,
   v[6]!+z.2.2.2.2.2.2.1,
   v[7]!+z.2.2.2.2.2.2.2]

theorem feed_spec (v : List Word) (bs : Bytes) :
    compress v bs = feed v (rounds (schedule bs) (beginState v) 64) := rfl

theorem compress_size (v : List Word) (bs : Bytes) : (compress v bs).length=8 := by
  rw [feed_spec];rfl

theorem bank_eight {v : List Word} (b : Bank m a v) (hv : v.length=8) :
    m.readLE a 4 = v[0]!.toNat ∧
    m.readLE (a+4) 4 = v[1]!.toNat ∧
    m.readLE (a+8) 4 = v[2]!.toNat ∧
    m.readLE (a+12) 4 = v[3]!.toNat ∧
    m.readLE (a+16) 4 = v[4]!.toNat ∧
    m.readLE (a+20) 4 = v[5]!.toNat ∧
    m.readLE (a+24) 4 = v[6]!.toNat ∧
    m.readLE (a+28) 4 = v[7]!.toNat :=
  ⟨b 0 (by omega),
   b 1 (by omega),
   b 2 (by omega),
   b 3 (by omega),
   b 4 (by omega),
   b 5 (by omega),
   b 6 (by omega),
   b 7 (by omega)⟩

theorem bank_of_eight {v : List Word} (hv : v.length=8)
    (x0 : m.readLE a 4=v[0]!.toNat)
    (x1 : m.readLE (a+4) 4=v[1]!.toNat)
    (x2 : m.readLE (a+8) 4=v[2]!.toNat)
    (x3 : m.readLE (a+12) 4=v[3]!.toNat)
    (x4 : m.readLE (a+16) 4=v[4]!.toNat)
    (x5 : m.readLE (a+20) 4=v[5]!.toNat)
    (x6 : m.readLE (a+24) 4=v[6]!.toNat)
    (x7 : m.readLE (a+28) 4=v[7]!.toNat) : Bank m a v := by
  intro j hj
  match j with
  | 0 => exact x0
  | 1 => exact x1
  | 2 => exact x2
  | 3 => exact x3
  | 4 => exact x4
  | 5 => exact x5
  | 6 => exact x6
  | 7 => exact x7
  | _+8 => omega

def writeState (m : Memory) (d : Nat) (v : List Word) :=
  let m := m.writeLE d 4 v[0]!.toNat
  let m := m.writeLE (d+4) 4 v[1]!.toNat
  let m := m.writeLE (d+8) 4 v[2]!.toNat
  let m := m.writeLE (d+12) 4 v[3]!.toNat
  let m := m.writeLE (d+16) 4 v[4]!.toNat
  let m := m.writeLE (d+20) 4 v[5]!.toNat
  let m := m.writeLE (d+24) 4 v[6]!.toNat
  let m := m.writeLE (d+28) 4 v[7]!.toNat
  m

theorem writeState_frame (m : Memory) (d : Nat) (v : List Word) :
    MemFrame m (writeState m d v) [(d,d+32)] := by
  unfold writeState
  iterate 8 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem state_ok (m : Memory) (d : Nat) (v : List Word) (hv : v.length=8) :
    Bank (writeState m d v) d v := by
  apply bank_of_eight hv
  all_goals
    unfold writeState
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
    rw [readLE_writeLE_self]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)

end W32


namespace W64
open Spec.SHA512 (Word round schedule compress)
abbrev Vector := Spec.SHA512.State

def beginState (vs : List Word) : Vector :=
  (vs[0]!,vs[1]!,vs[2]!,vs[3]!,vs[4]!,vs[5]!,vs[6]!,vs[7]!)

def asList (z : Vector) : List Word :=
  [z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2]

def feed (v : List Word) (z : Vector) : List Word :=
  [v[0]!+z.1,
   v[1]!+z.2.1,
   v[2]!+z.2.2.1,
   v[3]!+z.2.2.2.1,
   v[4]!+z.2.2.2.2.1,
   v[5]!+z.2.2.2.2.2.1,
   v[6]!+z.2.2.2.2.2.2.1,
   v[7]!+z.2.2.2.2.2.2.2]

theorem feed_spec (v : List Word) (bs : Bytes) :
    compress v bs = feed v (rounds (schedule bs) (beginState v) 80) := rfl

theorem compress_size (v : List Word) (bs : Bytes) : (compress v bs).length=8 := by
  rw [feed_spec];rfl

theorem bank_eight {v : List Word} (b : Bank m a v) (hv : v.length=8) :
    m.readLE a 8 = v[0]!.toNat ∧
    m.readLE (a+8) 8 = v[1]!.toNat ∧
    m.readLE (a+16) 8 = v[2]!.toNat ∧
    m.readLE (a+24) 8 = v[3]!.toNat ∧
    m.readLE (a+32) 8 = v[4]!.toNat ∧
    m.readLE (a+40) 8 = v[5]!.toNat ∧
    m.readLE (a+48) 8 = v[6]!.toNat ∧
    m.readLE (a+56) 8 = v[7]!.toNat :=
  ⟨b 0 (by omega),
   b 1 (by omega),
   b 2 (by omega),
   b 3 (by omega),
   b 4 (by omega),
   b 5 (by omega),
   b 6 (by omega),
   b 7 (by omega)⟩

theorem bank_of_eight {v : List Word} (hv : v.length=8)
    (x0 : m.readLE a 8=v[0]!.toNat)
    (x1 : m.readLE (a+8) 8=v[1]!.toNat)
    (x2 : m.readLE (a+16) 8=v[2]!.toNat)
    (x3 : m.readLE (a+24) 8=v[3]!.toNat)
    (x4 : m.readLE (a+32) 8=v[4]!.toNat)
    (x5 : m.readLE (a+40) 8=v[5]!.toNat)
    (x6 : m.readLE (a+48) 8=v[6]!.toNat)
    (x7 : m.readLE (a+56) 8=v[7]!.toNat) : Bank m a v := by
  intro j hj
  match j with
  | 0 => exact x0
  | 1 => exact x1
  | 2 => exact x2
  | 3 => exact x3
  | 4 => exact x4
  | 5 => exact x5
  | 6 => exact x6
  | 7 => exact x7
  | _+8 => omega

def writeState (m : Memory) (d : Nat) (v : List Word) :=
  let m := m.writeLE d 8 v[0]!.toNat
  let m := m.writeLE (d+8) 8 v[1]!.toNat
  let m := m.writeLE (d+16) 8 v[2]!.toNat
  let m := m.writeLE (d+24) 8 v[3]!.toNat
  let m := m.writeLE (d+32) 8 v[4]!.toNat
  let m := m.writeLE (d+40) 8 v[5]!.toNat
  let m := m.writeLE (d+48) 8 v[6]!.toNat
  let m := m.writeLE (d+56) 8 v[7]!.toNat
  m

theorem writeState_frame (m : Memory) (d : Nat) (v : List Word) :
    MemFrame m (writeState m d v) [(d,d+64)] := by
  unfold writeState
  iterate 8 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem state_ok (m : Memory) (d : Nat) (v : List Word) (hv : v.length=8) :
    Bank (writeState m d v) d v := by
  apply bank_of_eight hv
  all_goals
    unfold writeState
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
    rw [readLE_writeLE_self]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)

end W64

end Sha
end HarnessX86.Process
