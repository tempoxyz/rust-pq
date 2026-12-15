import HarnessX86.HashProof
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Auth

/-- The complete fold state of Algorithm 11/17, including the index that
is implicit in the specification's byte output. -/
def state (p : Spec.Params) (v : Bytes) (idx ti : Nat) (auth : Bytes) (j : Nat)
    (pk : Bytes) (a : Spec.Adrs) :=
  (List.range j).foldl (fun (st : Bytes × Nat) i =>
    let (node, k) := st
    if (idx / 2 ^ i) % 2 = 0 then
      let k := k / 2
      (Spec.H p pk { a with word2 := i + 1, word3 := k } (node ++ Spec.block p auth i), k)
    else
      let k := (k - 1) / 2
      (Spec.H p pk { a with word2 := i + 1, word3 := k } (Spec.block p auth i ++ node), k))
    (v, ti)

variable (p : Spec.Params) (v : Bytes) (idx ti : Nat) (auth : Bytes) (j : Nat)
  (pk : Bytes) (a : Spec.Adrs)

theorem descend (i j : Nat) : i / 2^(j+1) = i / 2^j / 2 := by
  rw [Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem parent (same : ∀ i, i < j → (idx/2^i)%2 = (ti/2^i)%2) : (state p v idx ti auth j pk a).2 = ti / 2^j := by
  induction j with
  | zero => simp [state]
  | succ j ih =>
    specialize ih (fun i hi => same i (by omega))
    unfold state at ih ⊢
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,descend ti]
    simp only [ih,same j (by omega)]
    split
    · rfl
    · dsimp; omega

def pair (k : Nat) (x y : Bytes) := if k%2=0 then x++y else y++x

theorem step (same : ∀ i, i < j → (idx/2^i)%2 = (ti/2^i)%2) (eq : (idx/2^j)%2 = (ti/2^j)%2) :
    Spec.climb p v idx ti auth (j+1) pk a =
      Spec.H p pk {a with word2:=j+1,word3:=ti/2^j/2}
        (pair (ti/2^j) (Spec.climb p v idx ti auth j pk a) (Spec.block p auth j)) := by
  change (state p v idx ti auth (j+1) pk a).1 = _
  have h := parent p v idx ti auth j pk a same
  unfold state at h ⊢
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  simp only [h,eq,pair]
  split
  · rfl
  · rw [show (ti/2^j-1)/2 = ti/2^j/2 by omega]
    rfl

end Auth
end HarnessX86.Process
