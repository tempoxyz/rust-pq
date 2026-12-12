/- Accounting for the live prefix of the harness bump allocator. -/
import Harness.Sha2.Buf
open Arm64 ProofLib Harness.Alloc

namespace Harness.Sha2.Buf

arm64_proof_prelude

abbrev spent (lo budget : Nat) : SepProp :=
  ∃∗ hi : Nat, ⌜lo ≤ hi ∧ hi ≤ 0x1000000 ∧ hi ≤ lo + budget⌝ ∗
    memRegion (newPtr1 lo) (hi-lo) ∗ HeapAt hi

theorem mark {a b lim : Nat} (h : a ≤ b) (f : b ≤ 0x1000000) (g : b ≤ a+lim) :
    memRegion (newPtr1 a) (b-a) ∗ HeapAt b ⊢ spent a lim := by
  refine Entails.sepExists_right b ?_
  exact Entails.pure_right ⟨h,f,g⟩ (Entails.refl _)

theorem join (a b c : Nat) (h : a ≤ b) (k : b ≤ c) (f : c ≤ 0x1000000) :
    memRegion (newPtr1 a) (b-a) ∗ memRegion (newPtr1 b) (c-b) =
      memRegion (newPtr1 a) (c-a) := by
  rw [show c-a = b-a+(c-b) by omega, adjacent _ _ _ (by omega), Nat.add_sub_of_le h]

theorem stop (a b n limit : Nat) (hl : a ≤ b) (hf : b+n ≤ 0x1000000)
    (hg : b+n ≤ a+limit) :
    memRegion (newPtr1 a) (b-a) ∗
    (∃∗ c : Nat, ⌜b ≤ c ∧ c ≤ b+n⌝ ∗ memRegion (newPtr1 b) (c-b) ∗ HeapAt c) ⊢
      spent a limit := by
  rw [sepExists_sepConj_right]
  refine Entails.sepExists_elim fun c => ?_
  rw [sepConj_left_comm]
  refine Entails.pure_left fun ⟨hb,hc⟩ => ?_
  rw [← sepConj_assoc,join a b c hl hb (by omega)]
  exact mark (by omega) (by omega) (by omega)

/-- Two vector allocations, followed by the bounded scratch allocation of SHA. -/
theorem finish (off : Nat) (a b : List (BitVec 8)) (p q n limit : Nat)
    (hp : a.length = p) (hq : b.length = q) (hf : off+p+q+n ≤ 0x1000000)
    (hg : p+q+n ≤ limit) :
    (newPtr1 off ↦ₛ a) ∗ (newPtr1 (off+p) ↦ₛ b) ∗
      (∃∗ c : Nat, ⌜off+p+q ≤ c ∧ c ≤ off+p+q+n⌝ ∗
        memRegion (newPtr1 (off+p+q)) (c-(off+p+q)) ∗ HeapAt c) ⊢ spent off limit := by
  refine Entails.trans (sepConj_mono (pointsToBytes_entails_memRegion_of_length hp)
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hq))) ?_
  rw [← sepConj_assoc,← adjacent _ _ _ (by omega)]
  refine Entails.trans (Entails.of_eq ?_) (stop off (off+p+q) n limit (by omega) hf (by omega))
  rw [show off+p+q-off = p+q by omega]

end Harness.Sha2.Buf
