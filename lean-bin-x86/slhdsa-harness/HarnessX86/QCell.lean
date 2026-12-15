import HarnessX86.QStream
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

def pad (n : Nat) := D32.trailer (64+(22+n))
def cell (ad : Spec.Adrs) (n : Nat) (msg : Bytes) :=
  ad.compress ++ msg ++ pad n

theorem pad_len (h : n≤33) : (pad n).length=42-n := by
  simp only [pad,D32.trailer,List.length_append,List.length_singleton,List.length_replicate,tlen]
  omega

theorem cell_len (ad : Spec.Adrs) (h : n≤33) (l : msg.length=n) : (cell ad n msg).length=64 := by
  simp only [cell,List.length_append,comp_len,l,pad_len h]
  omega

theorem takeFrom {α : Type} {a b : List α} {n : Nat} (ha : a.length=n) :
    (a++b).take n=a := by rw [← ha,List.take_left]

theorem dropFrom {α : Type} {a b : List α} {n : Nat} (ha : a.length=n) :
    (a++b).drop n=b := by rw [← ha,List.drop_left]

theorem keepHead (ad : Spec.Adrs) (n : Nat) (msg : Bytes) :
    (cell ad n msg).take 18=head ad := by
  simp only [cell,compressed,List.append_assoc]
  exact takeFrom (head_len _)

theorem keepPayload (ad : Spec.Adrs) (l : msg.length=n) :
    ((cell ad n msg).drop 22).take n=msg := by
  rw [cell,List.append_assoc,dropFrom (comp_len _),takeFrom l]

theorem keepPad (ad : Spec.Adrs) (l : msg.length=n) :
    (cell ad n msg).drop (22+n)=pad n := by
  exact dropFrom (by rw [List.length_append,comp_len,l])

theorem act (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32)
    (hp : pk.length=n) (hm : msg.length=n) (ad : Spec.Adrs) :
    Spec.F p pk ad msg =
    (Portable.hash (Spec.SHA256.compress (Seed.short pk n) (cell ad n msg))).take n := by
  rw [Spec.F,hf]
  simp only [hn]
  have q : (ad.compress++msg).length=22+n := by rw [List.length_append,comp_len,hm]
  have e := D32.final_len (ad.compress++msg) (by omega)
  have z : D32.final (ad.compress++msg)=cell ad n msg := by rw [D32.final,q];rfl
  rw [List.append_assoc _ ad.compress msg,D32.seeded hp (by omega), e,
    show 64/64=1 by decide,D32.single e,z]
  rfl

theorem F_len (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32)
    (hp : pk.length=n) (hm : msg.length=n) (ad : Spec.Adrs) :
    (Spec.F p pk ad msg).length=n := by
  rw [act hf hn h hp hm,List.length_take,Portable.hash_len,W32.compress_size];omega

theorem prf (hf : p.family=.sha2) (pk sk : Bytes) (ad : Spec.Adrs) :
    Spec.PRF p pk sk ad = Spec.F p pk ad sk := by simp [Spec.PRF,Spec.F,hf]

theorem chain_len (hf : p.family=.sha2) (hn : p.n=n) (h : n≤32)
    (hp : pk.length=n) (hm : msg.length=n) (ad : Spec.Adrs) (i steps : Nat) :
    (Spec.chain p msg i steps pk ad).length=n := by
  induction steps with
  | zero => exact hm
  | succ k ih =>
    simp only [Spec.chain,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact F_len hf hn h hp ih _

end Sha.Digest
end HarnessX86.Process
