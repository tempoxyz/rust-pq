/- Reason about consumed arena slices without losing ownership of disused bytes. -/
import Harness.Sha2.Grow

open Arm64 ProofLib Harness.Alloc

namespace Harness.Sha2.Buf
arm64_proof_prelude

theorem release (p : BitVec 64) (xs : List (BitVec 8)) (n c : Nat)
    (h : xs.length = n) (hn : n ≤ c) (hc : c ≤ 2^64) :
    (p ↦ₛ xs) ∗ memRegion (p + BitVec.ofNat 64 n) (c-n) ⊢ memRegion p c := by
  rw [memRegion_split_le p n c hn hc]
  exact sepConj_mono_left (pointsToBytes_entails_memRegion_of_length h)

theorem prepend (a b cost limit : Nat) (hab : a ≤ b) (h : b+cost ≤ a+limit) :
    memRegion (newPtr1 a) (b-a) ∗ spent b cost ⊢ spent a limit := by
  unfold spent
  rw [sepExists_sepConj_right]
  refine Entails.sepExists_elim fun c => ?_
  rw [sepConj_left_comm]
  refine Entails.pure_left fun ⟨u,v,w⟩ => ?_
  rw [← sepConj_assoc,join a b c hab u v]
  exact mark (by omega) v (by omega)

theorem shaScratch (a : Nat) (f : a + 1024 ≤ 0x1000000) :
    SF.HeapPost a ⊢ spent a 1024 := by
  refine Entails.sepExists_elim fun c => Entails.pure_left fun ⟨h,k⟩ => ?_
  exact mark h (by omega) k

theorem finishPrefix (off lo cap limit : Nat) (data : List (BitVec 8)) (n : Nat)
    (hab : off ≤ lo) (hd : data.length = n) (hc : n ≤ cap)
    (hf : lo+cap+1024 ≤ 0x1000000) (h : lo+cap+1024 ≤ off+limit) :
    memRegion (newPtr1 off) (lo-off) ∗
    (newPtr1 lo ↦ₛ data) ∗ memRegion (newPtr1 lo + BitVec.ofNat 64 n) (cap-n) ∗
    SF.HeapPost (lo+cap) ⊢ spent off limit := by
  rw [← sepConj_assoc _ (memRegion (newPtr1 lo + BitVec.ofNat 64 n) (cap-n))]
  refine Entails.trans (sepConj_mono_right (sepConj_mono
    (release _ _ _ _ hd hc (by omega)) (shaScratch _ hf))) ?_
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left (Entails.of_eq ?_))
    (prepend off (lo+cap) 1024 limit (by omega) h)
  simpa only [Nat.add_sub_cancel_left] using join off lo (lo+cap) hab (by omega) (by omega)

end Harness.Sha2.Buf
