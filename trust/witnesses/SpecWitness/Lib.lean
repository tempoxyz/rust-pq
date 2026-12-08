/-
Shared pieces for the satisfiability witnesses: the empty byte slice, a 256-byte context,
and the facts about them the witnesses use.
-/
import Trust.SatGoal
import Slhdsa
import Ct
import Facade
import Platform

open Aeneas Aeneas.Std

namespace SpecWitness

/-- The empty byte slice. -/
abbrev e0 : Slice U8 := Slice.new U8

/-- A context of 256 zero bytes: one more than the longest context signing accepts. -/
def ctx256 : Slice U8 := Slice.from (List.replicate 256 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem ctx256_long : 255 < ctx256.length := by
  simp only [ctx256, Slice.length, Slice.from_val, List.length_replicate]; decide

theorem ctx0_le : e0.length ≤ 255 := by simp

/-- The empty message leaves room for any slack a parameter set needs. -/
theorem room0 (k : Nat) (hk : k ≤ 4294967295 := by decide) : slhdsa.Room (e0.length) k := by
  simp only [slhdsa.Room, Slice.length, Slice.new_val, List.length_nil, Nat.zero_add]
  constructor <;> scalar_tac

/-- A signer whose result maps to the specification's signature returns a signature when the
context is at most 255 bytes, since the specification then returns one. -/
theorem some_of_map_slhSign {α : Type} {f : α → Spec.Bytes} {r : Option α} {p : Spec.Params}
    {m c sk a : Spec.Bytes} (h : r.map f = Spec.slhSign p m c sk a) (hc : c.length ≤ 255) :
    ∃ s, r = some s := by
  cases r with
  | none =>
    have : ¬ c.length > 255 := by omega
    simp [Spec.slhSign, this] at h
  | some s => exact ⟨s, rfl⟩

theorem bytes_e0_len : (slhdsa.bytes e0.val).length ≤ 255 := by simp [slhdsa.bytes]

theorem e0_144 : e0.length + 144 ≤ Usize.max := by
  simp only [Slice.length, Slice.new_val, List.length_nil, Nat.zero_add]; scalar_tac

/-- A slice of n zero bytes. -/
def bz (n : Nat) (h : n ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from (List.replicate n 0#u8) (by rw [List.length_replicate]; scalar_tac)

@[simp] theorem bz_len (n : Nat) (h : n ≤ 4294967295) : (bz n h).length = n := by
  simp only [bz, Slice.length, Slice.from_val, List.length_replicate]

@[simp] theorem bz_val (n : Nat) (h : n ≤ 4294967295) : (bz n h).val = List.replicate n 0#u8 := by
  simp only [bz, Slice.from_val]

/-- The sha2_128s parameter set, used for the theorems stated over any parameter set. -/
abbrev P : slhdsa.params.Params := slhdsa.sets.sha2_128s.params.PARAMS
abbrev hp : slhdsa.PN P 16#usize := slhdsa.sha2_128s.pn

theorem sigBytes_le : (slhdsa.paramsS P).sigBytes ≤ 4294967295 := by
  rw [slhdsa.sha2_128s.hP]; decide

/-- A zero signature of the length sha2_128s expects. -/
def sigP : Slice U8 := bz (slhdsa.paramsS P).sigBytes sigBytes_le

theorem sigP_len : sigP.length = (slhdsa.paramsS P).sigBytes := bz_len _ _

theorem e0_ne_sig : e0.length ≠ (slhdsa.paramsS P).sigBytes := by
  rw [slhdsa.sha2_128s.hP]; simp; decide

theorem slack_le : slhdsa.msgSlack (16#usize).val ≤ 4294967295 := by simp [slhdsa.msgSlack]
theorem slack257_le : slhdsa.msgSlack (16#usize).val + 257 ≤ 4294967295 := by simp [slhdsa.msgSlack]


end SpecWitness
