import Harness.Sha2.Xmss32Rec
import Harness.Sha2.Wots32Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

set_option maxRecDepth 30000 in
theorem node_ok (k : Nat) (ht : k < 32 → Node k) :
    subroutine_ok Harness.Text.textProg 0x2270d0#64 (xmssSpec k) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seed, sk, pk, layer, tree, i⟩ R s0 hp hr hpre ha
  simp only [xmssSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6,hsk,hk⟩,hm⟩ := hpre
  rw [split s0.sp k hk] at hm
  refine ⟨_,Satisfies.mono (Entails.of_eq ?_) hm,pro s0
    (memRegion out 32 ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗ ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
         (skp ↦ₛ sk) ∗ RoX ∗ stackFrameAt (s0.sp - 304#64) (below k) ∗
      memRegion (s0.sp - 304#64) 224) _ _ hp hr ha ?_⟩
  · frame_perm
  intro s p r a sp o keep
  have g : (BitVec.ofNat 32 k = 0#32) = (k = 0) := by
    apply propext
    constructor
    · intro eq
      have eq' := congrArg BitVec.toNat eq
      simp at eq'
      omega
    · rintro rfl; rfl
  simp only [h3,g] at p
  refine Harness.Sha2.Sched.pre_eq ?_ (ht hk s sk pk hsk (saved s0) _ _ p r a
    (o.trans (keep.1 _ (by decide)).symm) (by rw [keep.1 _ (by decide)]; exact h3) ?_)
  · rw [sp,keep.1 0#5 (by decide),keep.1 1#5 (by decide),keep.1 4#5 (by decide),
      h0,h1,h4]; frame_perm
  intro t pt rt at' st kt
  refine Harness.Sha2.Sched.pre_eq ?_ (epi s0 t
    ((out ↦ₛ xmssS pk sk layer tree k i) ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗ ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
         (skp ↦ₛ sk) ∗ RoX ∗ stackFrameAt (s0.sp - 304#64) (below k) ∗
      memRegion (s0.sp - 304#64) 224)
    _ pt rt at' (st.trans sp) ((KeepRegs.mono (by decide) keep).trans kt) ?_)
  · rw [sp,keep.1 0#5 (by decide),keep.1 1#5 (by decide),keep.1 2#5 (by decide),
      keep.1 4#5 (by decide),keep.1 5#5 (by decide),keep.1 6#5 (by decide),
      h0,h1,h2,h4,h5,h6]
    frame_perm
  intro sf _ _ sfsp cs
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h, sfsp, cs⟩
  simp only [xmssSpec]
  rw [split s0.sp k hk]
  exact Entails.trans (sepConj_mono_left (clearSaved s0)) (Entails.of_eq (by frame_perm))

/-- Algorithm 9: both recursive call sites are discharged by height induction.
The root case uses the same contract as every child. -/
theorem xmss_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    ∀ k, subroutine_ok Harness.Text.textProg 0x2270d0#64 (xmssSpec k) := by
  intro k
  induction k with
  | zero => exact node_ok 0 (fun _ => leaf (Wots32.wots_ok hms hmc))
  | succ k ih => exact node_ok (k+1) (fun hk => recurse hms hmc k hk ih)

end Harness.Sha2.Xmss32
