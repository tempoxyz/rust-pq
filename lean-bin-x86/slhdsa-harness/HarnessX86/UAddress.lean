import HarnessX86.UConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def encAddr (m : Memory) (d a : Nat) :=
  let r := m.writeLE d 1 (m.readLE (a+8) 1)
  let r := r.writeLE (d+1) 8 (revBytesNat 8 (m.readLE a 8))
  let r := r.writeLE (d+9) 1 (m.readLE (a+12) 1)
  let r := r.writeLE (d+10) 4 (revBytesNat 4 (m.readLE (a+16) 4))
  let r := r.writeLE (d+14) 4 (revBytesNat 4 (m.readLE (a+20) 4))
  r.writeLE (d+18) 4 (revBytesNat 4 (m.readLE (a+24) 4))

theorem encode (m : Memory) (d a : Nat) :
    MemFrame m (encAddr m d a) [(d,d+22)] ∧
    outBytes (encAddr m d a) d 22=(adrs m a).compress := by
  unfold encAddr
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  rw [out_join _ d 18 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 14 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 10 4,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 9 1,out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [out_join _ d 1 8,out_store,out_stable _ _ _ _ _ _ (by omega),out_store]
  simp only [single_byte,leBytes_rev,Digest.compressed,Digest.head,adrs]

theorem rev_4 (x : Nat) : revBytesNat 4 x%4294967296=revBytesNat 4 x := Portable.revMod x
theorem trim_4 (m : Memory) (a : Nat) : m.readLE a 4%4294967296=m.readLE a 4 :=
  Nat.mod_eq_of_lt (readLE_lt _ _ _)

end Sha.Thash
end HarnessX86.Process
