/- The outlined sha256::schedule, including its independent stack frame. -/
import Harness.Sha2.Portable.Copy
import Harness.Sha2.Portable.Loads
import Harness.Sha2.Portable.Setup

open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.Portable
arm64_proof_prelude

/-- Rust slice (x0, x1), offset x2, indirect 256-byte result x8. -/
def scheduleSpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat) where
  pre := fun (out, data, bs, off) s =>
    ⌜s.readReg64 (.gpr 0#5) = data ∧ s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 bs.length ∧
      s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 off ∧ s.readReg64 (.gpr 8#5) = out ∧
      off + 64 ≤ bs.length ∧ bs.length < 2 ^ 64⌝ ∗
    memRegion out 256 ∗ (data ↦ₛ bs) ∗ stackFrameAt s.sp 272
  post := fun (out, data, bs, off) s _ =>
    (out ↦ₛ enc32 (Spec.SHA256.schedule ((bs.drop off).take 64))) ∗ (data ↦ₛ bs) ∗
    stackFrameAt s.sp 272

theorem schedule_frame (sp : BitVec 64) :
    stackFrameAt sp 272 = memRegion (sp - 272#64) 64 ∗ memRegion (sp - 272#64 + 64#64) 192 ∗
      memRegion (sp - 272#64 + 256#64) 16 := by
  rw [stackFrameAt_eq_memRegion sp 272 (by decide),
    memRegion_split_le _ 64 272 (by decide) (by decide),
    memRegion_split_le (_ + _) 192 (272 - 64) (by decide) (by decide)]
  simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd]

theorem close_schedule (sp : BitVec 64) (bs : List (BitVec 8)) (hb : bs.length = 256)
    (fp : BitVec 64) :
    ((sp - 272#64) ↦ₛ bs) ∗ ((sp - 272#64 + 256#64) ↦₆₄ fp) ∗
       memRegion (sp - 272#64 + 264#64) 8 ⊢ stackFrameAt sp 272 := by
  refine Entails.trans (sepConj_mono (pointsToBytes_entails_memRegion_of_length hb)
    (sepConj_mono_left (pointsTo64_entails_memRegion _ _))) ?_
  rw [Sched.memRegion_merge (sp - 272#64 + 256#64) _ 8 8 16 (by bv_omega) rfl (by decide),
      Sched.memRegion_merge (sp - 272#64) _ 256 16 272 (by bv_omega) rfl (by decide),
      stackFrameAt_eq_memRegion sp 272 (by decide)]
  exact Entails.refl _

set_option maxHeartbeats 16000000 in
theorem schedule_ok : subroutine_ok Harness.Text.textProg 0x2347b0#64 scheduleSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, data, bs, off⟩ R s0 hpc hrun hpre hal
  simp only [scheduleSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx8, hoff, hlen⟩, hm⟩ := hpre
  let blk := (bs.drop off).take 64
  have hblk : blk.length = 64 := by
    unfold blk; rw [List.length_take, List.length_drop]; omega
  have hdata : (data ↦ₛ bs) = (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗
      ((data + BitVec.ofNat 64 off + 64#64) ↦ₛ (bs.drop off).drop 64) := by
    rw [pointsToBytes_take_drop data off bs (by omega),
      pointsToBytes_take_drop (data + BitVec.ofNat 64 off) 64 (bs.drop off)
        (by rw [List.length_drop]; omega)]
  let b := s0.sp - 272#64
  rw [hdata, schedule_frame, memRegion_eq_exists_bytes b 64 (by decide),
      memRegion_eq_exists_bytes (b + 64#64) 192 (by decide),
      memRegion_uncons (b + 256#64) (n := 16) (by decide) (by decide),
      memRegion_eq_exists_bytes out 256 (by decide)] at hm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceSub, sepExists_sepConj_left,
    sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨fp, zs, ys, old, hm⟩ := hm
  let D := (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off + 64#64) ↦ₛ (bs.drop off).drop 64) ∗
      memRegion (b + 264#64) 8
  have hm2 : s0.mem ⊨ ⌜zs.length = 192⌝ ∗ ⌜ys.length = 64⌝ ∗ ⌜old.length = 256⌝ ∗
      ((((b + 64#64) ↦ₛ zs) ∗ ((b + 256#64) ↦₆₄ fp) ∗
        (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (b ↦ₛ ys) ∗ (out ↦ₛ old) ∗ D)) ∗ R) :=
    Satisfies.mono (Entails.of_eq (by unfold D b; ac_rfl)) hm
  simp only [satisfies_pure_sepConj] at hm2
  obtain ⟨hz, hy, ho, hinit⟩ := hm2
  refine ⟨_, hinit, ?_⟩
  clear hm hinit
  refine setup s0 off (by omega) zs hz fp _ _ _ hpc hrun hal hx2 ?_
  intro s1 hp1 hr1 ha1 hs1 h0 h1 h2 hk1
  refine pre_eq ?_ (read_block s1 data off bs.length hoff hlen blk ys hblk hy
    (((b + 64#64) ↦ₛ List.replicate 192 0#8) ∗ ((b + 256#64) ↦₆₄ s0.readReg64 Reg.fp) ∗
      (out ↦ₛ old) ∗ D) _ _ hp1 hr1 ha1 (h1.trans hx1) h2 (h0.trans hx0) ?_)
  · rw [hs1]; unfold b; ac_rfl
  intro s2 hp2 hr2 ha2 hs2 h10 h9 hk2
  refine pre_eq ?_ (extend_loop s1.sp (Spec.SHA256.blockWords blk) (blockWords_length blk) 48 0 s2
    (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ ((b + 256#64) ↦₆₄ s0.readReg64 Reg.fp) ∗
      (out ↦ₛ old) ∗ D) _ _ rfl (by decide) hp2 hr2 ha2 h10 h9 ?_)
  · rw [arr0_eq _ _ (blockWords_length blk), hs1]; unfold b; ac_rfl
  intro s3 hp3 hr3 ha3 hs3 hk3
  have hk := (hk1.trans hk2).trans hk3
  have hs : s3.sp = b := hs3.trans (hs2.trans hs1)
  refine pre_eq ?_ (copy_return s3 out (s0.readReg64 Reg.fp) (enc32 (Spec.SHA256.schedule blk))
    old (schedule_enc_length blk) ho (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ D)
    _ _ hp3 hr3 ha3 ((hk.1 8#5 (by decide)).trans hx8) ?_)
  · rw [arr48_eq, hs, hs1]; unfold b; ac_rfl
  intro s4 hp4 hr4 hs4 hfp hk4
  have k := hk.toV.trans hk4
  refine SepWP.done (hp4.trans (hk.1 30#5 (by decide))) hr4
    ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [scheduleSpec]
    rw [hdata]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right
      (close_schedule s0.sp (enc32 (Spec.SHA256.schedule blk)) (schedule_enc_length blk)
        (s0.readReg64 Reg.fp))))
    rw [hs]; unfold D b blk; ac_rfl
  · rw [hs4, hs]; exact BitVec.sub_add_cancel _ _
  · exact ⟨k.1 19#5 (by decide), k.1 20#5 (by decide), k.1 21#5 (by decide),
      k.1 22#5 (by decide), k.1 23#5 (by decide), k.1 24#5 (by decide), k.1 25#5 (by decide),
      k.1 26#5 (by decide), k.1 27#5 (by decide), k.1 28#5 (by decide), hfp, k.2.2⟩

end Harness.Sha2.Portable
