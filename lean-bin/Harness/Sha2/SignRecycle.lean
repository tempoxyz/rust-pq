/- Reclaim a completed base-2^b vector, including alignment and old allocations. -/
import Harness.Sha2.Release
import Harness.Shake.Sign16B2bLib
import Harness.Shake.Fpk16Tree

open Arm64 ProofLib Harness.Alloc
namespace Harness.Sha2.Signing
arm64_proof_prelude

theorem recycle (lo cap gap off : Nat) (ptr : BitVec 64) (ds : List Nat)
    (v : Shake.Sign16.B2.VecOk ptr ds.length cap lo gap off) (h : 0 < ds.length) :
    (ptr ↦ₛ Shake.Fpk16.enc ds) ∗
    memRegion (ptr + BitVec.ofNat 64 (4*ds.length)) (4*cap-4*ds.length) ∗
    memRegion (newPtr1 lo) gap ⊢ memRegion (newPtr1 lo) (off-lo) := by
  obtain ⟨lc,_,_,avail,z⟩ := v
  rcases z with ⟨e,_⟩ | ⟨_,p,hp⟩
  · omega
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left (Buf.release _ _ _ _ (Shake.Fpk16.enc_length ds) (by omega) (by omega))) ?_
  rw [show ptr = newPtr1 (lo+gap) from p, show off-lo = gap+4*cap by omega, Buf.adjacent lo gap (4*cap) (by omega)]
  exact Entails.of_eq (by ac_rfl)

end Harness.Sha2.Signing
