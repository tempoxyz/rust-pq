import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Emit
import Harness.Sha2.PrfWide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
theorem putDigest (s : State) (out : BitVec 64) (st : List (BitVec 64)) (hst : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224044#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (next : ∀ t : State, t.pc = 0x224168#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 32#64) 32 ∗
       ((s.sp + 608#64) ↦ₛ (C512.enc64 st)) ∗
       (out ↦ₛ ((SF.digest st).take 32)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 32 ∗
       ((s.sp + 608#64) ↦ₛ (C512.enc64 st)) ∗
       memRegion out 32 ∗ F) post := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64, st = [a0, a1, a2, a3, a4, a5, a6, a7] :=
    match st, hst with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  rw [memRegion_split' (b := (s.sp + 32#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)] at next ⊢
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  simp only [sepConj_assoc] at next ⊢
  refine emit s out a0 a1 a2 a3 a4 a5 a6 a7 z32 z40 z48 z56 F target post hpc hrun hal x19 ?_
  intro t tp tr ta ts kt w32 w40 w48 w56 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts kt)
  have eq : ((SF.digest [a0, a1, a2, a3, a4, a5, a6, a7]).take 32) = [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] := by rw [SF.digest8,h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31];rfl
  rw [eq]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 32#64) w32) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 40#64) w40) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 48#64) w48) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 56#64) w56) ?_
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,
    BitVec.reduceAdd,sepConj_assoc]
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg32
