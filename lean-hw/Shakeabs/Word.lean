import Shakeabs.Funs
import Keccakscalar.Proof
import Slhdsa.Proofs.Shake256
import Spec.ShakeWords
open Aeneas Aeneas.Std Result
namespace slhdsa.PlatformShake
open Keccak (words)

theorem loaded (a : Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).bv = Spec.Keccak.laneBytes 0 (bytes a.val) :=
  Keccak.loaded a

theorem words_set {n : Usize} (a : Array U64 n) (i : Usize) (v : U64) :
    words (a.set i v) = (words a).setIfInBounds i.val v.bv := by
  apply _root_.Array.ext
  · simp [words]
  · intro j h1 h2
    simp only [words, Array.set_val_eq, List.getElem_toArray, List.getElem_map,
      List.getElem_set, _root_.Array.getElem_setIfInBounds]
    split <;> simp_all
end slhdsa.PlatformShake
