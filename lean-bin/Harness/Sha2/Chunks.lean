import Harness.Sha2.Kg16Ref
import Harness.Shake.WDigBase
namespace Harness.Sha2.Chunks
open Harness.Sha2.Kg16

/-- A strided array need only have the specified size for indices it contains. -/
theorem at_block (m : Nat) (f : Nat → List (BitVec 8)) (hf : ∀ j, j < m → (f j).length = 64) :
    ∀ i, i < m → Spec.SHA256.blockAt ((List.range m).flatMap f) i = f i := by
  induction m generalizing f with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases i with
    | zero => exact blockAt_zero _ _ (hf 0 (by omega))
    | succ i =>
      rw [blockAt_cons _ _ (hf 0 (by omega))]
      exact ih (fun j => f (Nat.succ j)) (fun j hj => hf _ (by omega)) i (by omega)

theorem total (m : Nat) (f : Nat → List (BitVec 8)) (hf : ∀ j, j < m → (f j).length = 64) :
    ((List.range m).flatMap f).length = 64 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun _ h => hf _ (by omega)),
      List.flatMap_singleton, hf _ (by omega)]
    omega

def words (ds : List Nat) := ds.map (BitVec.ofNat 32)
theorem enc32_words (ds : List Nat) : Sched.enc32 (words ds) = Shake.WDig.enc ds := by
  simp [words, Sched.enc32, Shake.WDig.enc, List.flatMap_map]

theorem digit (ds : List Nat) (i : Nat) (hi : i < ds.length) (hv : ds[i] < 16) :
    ((words ds).getD i 0#32).toNat = ds[i]! := by
  simp only [words,List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
  exact ofNat_toNat32 _ (by omega)
end Harness.Sha2.Chunks
