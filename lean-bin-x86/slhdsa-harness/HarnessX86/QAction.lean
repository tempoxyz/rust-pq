import HarnessX86.QCell
import HarnessX86.PCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Digest
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j stop start : Nat}

theorem hash_agrees (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32)
    (hp : pk.length=n) (hm : msg.length=n) (ad : Spec.Adrs) (i : Nat) :
    Portable.hashStep (Seed.short pk n) n (head ad) (pad n) msg i =
      Spec.F p pk {ad with word3:=i} msg := by
  rw [act hf hn h hp hm,cell,compressed]; rfl

theorem walk_agrees (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32)
    (hp : pk.length=n) (hm : msg.length=n) (ad : Spec.Adrs) (i k : Nat) :
    Portable.walk (Seed.short pk n) n (head ad) (pad n) msg i k =
      Spec.chain p msg i k pk ad := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Portable.walk_succ,ih,hash_agrees hf hn h hp (chain_len hf hn h hp hm _ _ _)]
    simp only [Spec.chain,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

def tagged (ad : Spec.Adrs) (i j : Nat) := if i<j then {ad with word3:=j-1} else ad

/-- The concrete padded block after a batch iteration, including a skipped chain. -/
theorem transformed (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32)
    (hp : pk.length=n) (hm : msg.length=n) (ad : Spec.Adrs) (i j : Nat) :
    Portable.transform (Seed.short pk n) n (cell ad n msg) i j =
      cell (tagged ad i j) n (Spec.chain p msg i (j-i) pk ad) := by
  unfold Portable.transform tagged
  by_cases hij : i<j
  · rw [ite_eq_left hij,ite_eq_left hij,keepHead,keepPad ad hm,Portable.msg,keepPayload ad hm,
      walk_agrees hf hn h hp hm,cell,compressed]
    rfl
  · rw [ite_eq_right hij,ite_eq_right hij,show j-i=0 by omega]
    rfl

theorem single_prf (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32)
    (hp : pk.length=n) (hm : sk.length=n) (ad : Spec.Adrs) (i : Nat) :
    Portable.transform (Seed.short pk n) n (cell ad n sk) i (i+1) =
      cell {ad with word3:=i} n (Spec.PRF p pk sk {ad with word3:=i}) := by
  rw [transformed hf hn h hp hm,prf hf,tagged,ite_eq_left (Nat.lt_succ_self _),
    show i+1-i=1 by omega,Nat.add_sub_cancel]
  rfl

theorem prf_len (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32) (hp : pk.length=n)
    (hm : sk.length=n) (ad : Spec.Adrs) : (Spec.PRF p pk sk ad).length=n := by
  rw [prf hf];exact F_len hf hn h hp hm _

end Sha.Digest
end HarnessX86.Process
