import HarnessX86.QRetag
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

def prfAddr (ad : Spec.Adrs) (i : Nat) : Spec.Adrs := {Spec.wotsSkAdrs ad with word2:=i}
def wotsAddr (ad : Spec.Adrs) (i : Nat) : Spec.Adrs := {ad with word2:=i, word3:=0}

theorem flip_counter (i : Nat) (h : i<256) : revBytesNat 4 i=16777216*i := by
  simp [revBytesNat,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.mul_comm]

/-- The preparation loops in key generation and recovery differ in their
    address domain (WOTS_PRF or WOTS_HASH) and the source of each payload. -/
def tagged (ad : Spec.Adrs) (i tag : Nat) : Spec.Adrs := {prfAddr ad i with typ := tag}

def preFill (m : Memory) (d : Nat) (ad : Spec.Adrs) (i : Nat) (tag : Nat := 5) :=
  let m := m.writeLE d 1 (ad.layer%256)
  let m := m.writeLE (d+1) 8 (revBytesNat 8 ad.tree)
  let m := m.writeLE (d+9) 1 (tag%256)
  let m := m.writeLE (d+10) 4 (revBytesNat 4 ad.keypair)
  let m := m.writeLE (d+14) 4 (16777216*i)
  m.writeLE (d+18) 4 0

theorem preFill_ok (m : Memory) (d : Nat) (ad : Spec.Adrs) (i : Nat) (h : i<256) (tag : Nat := 5) :
    MemFrame m (preFill m d ad i tag) [(d,d+22)] ∧
    outBytes (preFill m d ad i tag) d 22=(tagged ad i tag).compress := by
  unfold preFill
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  rw [out_join _ d 18 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 14 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 10 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 9 1,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 1 8,out_store,out_stable _ _ _ _ _ _ (by omega),out_store]
  rw [one_byte,← flip_counter i h,leBytes_rev,leBytes_rev,leBytes_rev,Digest.compressed]
  rw [one_byte,show leBytes 0 4=Spec.toByte 0 4 by decide +kernel]
  rfl

theorem cutZero (m : Memory) (d i k : Nat) (h : 0<k) :
    outBytes (m.writeLE (d+i) k 0) d (i+(k-1)) =
      outBytes m d i ++ leBytes 0 (k-1) := by
  rw [out_join,out_stable _ _ _ _ _ _ (by omega),out_take _ _ (k-1) k (by omega),out_store]
  congr 1
  apply List.ext_getElem
  · simp [leBytes]
  · intro j _ _;simp [leBytes]

end Sha.Keys
end HarnessX86.Process
