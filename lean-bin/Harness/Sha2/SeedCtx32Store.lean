import Harness.Sha2.SeedCtx32Add
import Harness.Sha2.SeedCtx32Spec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.Kg32

theorem stateOut (p : BitVec 64) (seed : List (BitVec 8)) (r : Spec.SHA256.State)
    (hr : rounds (Spec.SHA256.schedule (initialBlock seed)) st0 64 = r) :
    (p ↦ₛ enc32 (seedSt seed)) =
      ((p ↦₃₂ (r.1 + 0x6a09e667#32)) ∗
       ((p + 4#64) ↦₃₂ (r.2.1 + 0xbb67ae85#32)) ∗
       ((p + 8#64) ↦₃₂ (r.2.2.1 + 0x3c6ef372#32)) ∗
       ((p + 12#64) ↦₃₂ (r.2.2.2.1 + 0xa54ff53a#32)) ∗
       ((p + 16#64) ↦₃₂ (r.2.2.2.2.1 + 0x510e527f#32)) ∗
       ((p + 20#64) ↦₃₂ (r.2.2.2.2.2.1 + 0x9b05688c#32)) ∗
       ((p + 24#64) ↦₃₂ (r.2.2.2.2.2.2.1 + 0x1f83d9ab#32)) ∗
       ((p + 28#64) ↦₃₂ (r.2.2.2.2.2.2.2 + 0x5be0cd19#32))) := by
  unfold seedSt
  rw [show Spec.SHA256.H0 = [0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32] from rfl, SF256.compress_eq _ _ _ _ _ _ _ _ _ r hr,
    enc32_cells8]

theorem seedOut (p : BitVec 64) (seed : List (BitVec 8)) (h : seed.length = 32) :
    (p ↦ₛ seedBytes seed) =
      (p ↦ₛ C512.enc64 (seedSt512 seed)) ∗ ((p + 96#64) ↦ₛ enc32 (seedSt seed)) ∗ ((p + 64#64) ↦ₛ seed) := by
  simp only [seedBytes, pointsToBytes_append,List.length_append,C512.enc64_length,
    seedSt512_length,h,Nat.reduceMul,Nat.reduceAdd]
  frame_perm

set_option maxHeartbeats 16000000 in
theorem store (hmc : MemcpyOk) (s : State) (out pk : BitVec 64)
    (seed : List (BitVec 8)) (h : seed.length = 32) (r : Spec.SHA256.State)
    (hr : rounds (Spec.SHA256.schedule (initialBlock seed)) st0 64 = r)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x224a20#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hout : s.readReg64 (.gpr 19#5) = out) (hpk : s.readReg64 (.gpr 20#5) = pk) (hf : Fed s r)
    (next : ∀ sf : State, sf.pc = 0x224a50#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → calleeSavedVRegs sf = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ seedBytes seed) ∗ (pk ↦ₛ seed) ∗ memRegion (s.sp + 160#64) 64 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 128 ∗ (pk ↦ₛ seed) ∗ ((s.sp + 160#64) ↦ₛ C512.enc64 (seedSt512 seed)) ∗ F) post := by
  have hcode := seedCtx_hasCode
  have hlen : (C512.enc64 (seedSt512 seed)).length = 64 := by simp
  rw [memRegion_split' (b := out) (N := 128) (n := 64) (k := 64) (b' := out + 64#64) rfl rfl (by decide),
    memRegion_split' (b := out + 64#64) (N := 64) (n := 32) (k := 32) (b' := out + 96#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  wp_sym_steps 4
  wp_reframe [memRegion (out + 64#64) 32,pk ↦ₛ seed]
  rw [show memRegion (out + 64#64) 32 = memRegion (out + 64#64) seed.length by rw [h]]
  rw [sepConj_assoc]
  refine call_memcpy hmc _ (out + 64#64) pk seed (by omega) _ 0x224a30#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,h]
  intro t tpc trun tal tsp cs _
  obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,_,cv⟩ := cs
  simp only [wp_norm] at tsp c19 c21 c22 c23 c24 c25 c26 c27 c28 cv
  rw [hout] at c19
  obtain ⟨g21,g22,g23,g24,g25,g26,g27,g28⟩ := hf
  rw [memRegion_split' (b := out + 96#64) (N := 32) (n := 4) (k := 28) (b' := out + 100#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out + 100#64) (N := 28) (n := 4) (k := 24) (b' := out + 104#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out + 104#64) (N := 24) (n := 4) (k := 20) (b' := out + 108#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out + 108#64) (N := 20) (n := 4) (k := 16) (b' := out + 112#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out + 112#64) (N := 16) (n := 4) (k := 12) (b' := out + 116#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out + 116#64) (N := 12) (n := 4) (k := 8) (b' := out + 120#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := out + 120#64) (N := 8) (n := 4) (k := 4) (b' := out + 124#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun u7 => ?_
  refine SepWP.exists_elim fun u6 => ?_
  refine SepWP.exists_elim fun u5 => ?_
  refine SepWP.exists_elim fun u4 => ?_
  refine SepWP.exists_elim fun u3 => ?_
  refine SepWP.exists_elim fun u2 => ?_
  refine SepWP.exists_elim fun u1 => ?_
  refine SepWP.exists_elim fun u0 => ?_
  wp_sym_steps 8
  wp_reframe [memRegion out 64, (s.sp + 160#64) ↦ₛ C512.enc64 (seedSt512 seed)]
  rw [show memRegion out 64 = memRegion out (C512.enc64 (seedSt512 seed)).length by rw [hlen]]
  rw [sepConj_assoc]
  refine call_memcpy hmc _ out (s.sp + 160#64) (C512.enc64 (seedSt512 seed)) (by omega) _ 0x224a50#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,trun]
  · unfold State.spAligned at *; simpa [wp_norm] using tal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,hlen]
  intro sf pc run al sp k _
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,kv⟩ := k
  simp only [wp_norm] at sp kv
  refine SepWP.weaken_pre ?_ (next sf pc run al (sp.trans tsp) (kv.trans cv))
  rw [seedOut _ _ h, stateOut _ _ r hr]
  simp only [wp_norm]
  sep_frame_apply Harness.Alloc.entails_frame_left
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 160#64) hlen)
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.SeedCtx32
