import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentPair
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

set_option maxHeartbeats 26000000 in
theorem store (s : State) (d : Args) (j i : Nat) (z54 z55 z56 z57 z58 z59 z60 z61 z62 z63 : BitVec 8)
    (g : Good d 16) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216ed4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Place s d j i)
    (next : ∀ t : State, t.pc = (if (i+1) = d.k then 0x216f30#64 else 0x216dc8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j (i+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i (j+1))) ∗
       ((s.sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i (j+1) + 1)) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 55#64) ↦₈ 0#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 56#64) ↦₈ 0#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 57#64) ↦₈ 0#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 58#64) ↦₈ 0#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 59#64) ↦₈ 0#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 60#64) ↦₈ 0#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 61#64) ↦₈ 0#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 176#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j + 1)) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64) ↦₈ z54) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 55#64) ↦₈ z55) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 56#64) ↦₈ z56) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 57#64) ↦₈ z57) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 58#64) ↦₈ z58) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 59#64) ↦₈ z59) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 60#64) ↦₈ z60) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 61#64) ↦₈ z61) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ z62) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ z63) ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x27, x28, x29⟩ := r
  have hk := g.km
  have bx := atIndex_bound d i (j+1) g hi
  have st : BitVec.ofNat 64 (64*i) + 64#64 = BitVec.ofNat 64 (64*(i+1)) := by
    rw [show 64*(i+1) = 64*i + 64 by omega,BitVec.ofNat_add]
  have step : BitVec.ofNat 64 (d.start 16 i+31+16*j) + BitVec.ofNat 64 (16*(d.a+1)) = BitVec.ofNat 64 (d.start 16 (i+1)+31+16*j) := by
    rw [← BitVec.ofNat_add,Args.start_inc];congr 1;omega
  have z : BitVec.ofNat 64 (64*d.k) = BitVec.ofNat 64 (64*(i+1)) ↔ i+1=d.k := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  wp_sym_steps 23
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk24.w32_of _ (by omega : atIndex d i (j+1) < 2^32),
      Chain16.ofNat_succ32] <;> try frame_perm
  · simp [wp_norm,z]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;>
      first | assumption | exact st | exact step | rfl | bv_omega
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem pad (s : State) (d : Args) (j i : Nat)
    (g : Good d 16) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216ed4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Place s d j i)
    (next : ∀ t : State, t.pc = (if (i+1) = d.k then 0x216f30#64 else 0x216dc8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j (i+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i (j+1))) ∗
       ((s.sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i (j+1) + 1)) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64) ↦ₛ ([0x80#8] ++ List.replicate 7 0#8 ++ [0x03#8,0xb0#8])) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j + 1)) ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64) 10 ∗ F) post := by
  rw [memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64)) (N := 10) (n := 1) (k := 9)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 55#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 55#64)) (N := 9) (n := 1) (k := 8)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 56#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 56#64)) (N := 8) (n := 1) (k := 7)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 57#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 57#64)) (N := 7) (n := 1) (k := 6)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 58#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 58#64)) (N := 6) (n := 1) (k := 5)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 59#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 59#64)) (N := 5) (n := 1) (k := 4)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 60#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 60#64)) (N := 4) (n := 1) (k := 3)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 61#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 61#64)) (N := 3) (n := 1) (k := 2)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 62#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 62#64)) (N := 2) (n := 1) (k := 1)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 63#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide)]
  simp only [sepConj_assoc,memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z63 => ?_
  refine SepWP.exists_elim fun z62 => ?_
  refine SepWP.exists_elim fun z61 => ?_
  refine SepWP.exists_elim fun z60 => ?_
  refine SepWP.exists_elim fun z59 => ?_
  refine SepWP.exists_elim fun z58 => ?_
  refine SepWP.exists_elim fun z57 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z55 => ?_
  refine SepWP.exists_elim fun z54 => ?_
  refine store s d j i z54 z55 z56 z57 z58 z59 z60 z61 z62 z63 g hi F target post hpc hrun hal r ?_
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct)
  simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
    pointsToBytes_cons,pointsToBytes_nil,emp_sepConj,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]

end Path

end Harness.Sha2.Fpk16
