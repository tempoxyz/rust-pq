import HarnessX86.EBytes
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
open Spec.SHA256 (word blockWords)

def swaps (bs : Bytes) (n : Nat) : Bytes :=
  enc ((List.range n).map fun i => word bs (4*i))

theorem swaps_len (bs : Bytes) (n : Nat) : (swaps bs n).length=4*n := by
  rw [swaps,enc_size,List.length_map,List.length_range]

theorem word_left (xs ys : Bytes) (i : Nat) (hi : i+4≤xs.length) :
    word (xs++ys) i=word xs i := by
  simp only [Spec.SHA256.word,List.getElem!_eq_getElem?_getD]
  repeat rw [List.getElem?_append_left (by omega)]

theorem word_right (xs ys : Bytes) (i : Nat) :
    word (xs++ys) (xs.length+i)=word ys i := by
  simp only [Spec.SHA256.word,List.getElem!_eq_getElem?_getD]
  repeat rw [List.getElem?_append_right (by omega)]
  simp [Nat.add_assoc]

theorem swaps_join (xs ys : Bytes) (i j : Nat) (h : xs.length=4*i) :
    swaps (xs++ys) (i+j)=swaps xs i++swaps ys j := by
  rw [swaps,List.range_add,List.map_append,List.map_map,enc_append]
  congr 1
  · apply congrArg enc
    apply List.map_congr_left
    intro u hu
    exact word_left _ _ _ (by have := List.mem_range.mp hu;omega)
  · apply congrArg enc
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply,Nat.mul_add,← h,word_right]

theorem swaps_zero (n : Nat) :
    swaps (List.replicate (4*n) 0#8) n=List.replicate (4*n) 0#8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,← List.replicate_append_replicate,swaps_join _ _ n 1 (by simp),ih]
    rfl

theorem swap_one (m : Memory) (a : Nat) :
    swaps (outBytes m a 4) 1=leBytes (revBytesNat 4 (m.readLE a 4)) 4 := by
  change leBytes (word (outBytes m a 4) 0).toNat 4 ++ [] = _
  rw [word32 _ _ _ _ (by decide),Nat.add_zero,List.append_nil]

theorem swap_four (m : Memory) (a : Nat) :
    swaps (outBytes m a 16) 4=leBytes (pack4 (m.readLE a 16)) 16 := by
  rw [out_join m a 12 4,out_join m a 8 4,out_join m a 4 4,
    swaps_join _ _ 3 1 (by simp [out_len]),swaps_join _ _ 2 1 (by simp [out_len]),
    swaps_join _ _ 1 1 (by rw [out_len]),pack_bytes]
  simp only [swap_one,leBytes_rev]

theorem of_swaps (e : outBytes m a 64=swaps bs 16) : Bank m a (blockWords bs) :=
  Bank.load (by decide) (by simp [blockWords]) e

end W32

end Sha
end HarnessX86.Process
