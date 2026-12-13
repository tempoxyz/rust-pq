import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Sched
import Harness.Sha2.HMsg16Init
import Harness.Sha2.SeedCtx16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem asWords (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) :
    cellsO p 0 (arr (Spec.SHA256.blockWords [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]) 0) =
      ((p ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
       ((p + 8#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗
       ((p + 16#64) ↦₆₄ ((b20 ++ b21 ++ b22 ++ b23) ++ (b16 ++ b17 ++ b18 ++ b19))) ∗
       ((p + 24#64) ↦₆₄ ((b28 ++ b29 ++ b30 ++ b31) ++ (b24 ++ b25 ++ b26 ++ b27))) ∗
       ((p + 32#64) ↦₆₄ ((b36 ++ b37 ++ b38 ++ b39) ++ (b32 ++ b33 ++ b34 ++ b35))) ∗
       ((p + 40#64) ↦₆₄ ((b44 ++ b45 ++ b46 ++ b47) ++ (b40 ++ b41 ++ b42 ++ b43))) ∗
       ((p + 48#64) ↦₆₄ ((b52 ++ b53 ++ b54 ++ b55) ++ (b48 ++ b49 ++ b50 ++ b51))) ∗
       ((p + 56#64) ↦₆₄ ((b60 ++ b61 ++ b62 ++ b63) ++ (b56 ++ b57 ++ b58 ++ b59))) ∗
       ((p + 64#64) ↦ₛ List.replicate 192 0#8)) := by
  rw [arr0_eq _ _ (blockWords_length _),blockWords64,words16]
  simp only [sepConj_assoc]
  rw [SeedCtx16.pair_r (a := p) (b := p + 4#64) rfl,
    SeedCtx16.pair_r (a := p + 8#64) (b := p + 12#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 16#64) (b := p + 20#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 24#64) (b := p + 28#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 32#64) (b := p + 36#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 40#64) (b := p + 44#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 48#64) (b := p + 52#64) (by rw [BitVec.add_assoc]; rfl),
    SeedCtx16.pair_r (a := p + 56#64) (b := p + 60#64) (by rw [BitVec.add_assoc]; rfl)]

set_option maxHeartbeats 12000000 in
theorem compute (s : State) (blk : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216074#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 240#64))
    (x8 : s.readReg64 (.gpr 8#5) = 48#64)
    (next : ∀ (t : State) (v : Spec.SHA256.State), t.pc = 0x2161c8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      v = rounds (Spec.SHA256.schedule blk) st0 64 →
      RegsC t v →
      HC t →
      t.readReg64 (.gpr 6#5) = BitVec.setWidth 64 v.2.1 →
      t.readReg64 (.gpr 2#5) = BitVec.setWidth 64 v.2.2.2.2.2.1 →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 176#64) 256 ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (cellsO (s.sp + 176#64) 0 (arr (Spec.SHA256.blockWords blk) 0) ∗
       KTab ∗ F) post := by
  refine sched_loop (s.sp + 176#64) (Spec.SHA256.blockWords blk) (blockWords_length _)
    48 0 s _ _ _ rfl (by decide) hpc hrun hal (by rw [x26];bv_omega) x8 ?_
  intro a ap ar aa asp ka
  refine init a _ _ _ ap ar aa ?_
  intro b bp br ba bsp b3 b4 b14 rb cb kb
  obtain ⟨wl,hw⟩ : ∃ wl, wl = Spec.SHA256.schedule blk := ⟨_, rfl⟩
  have hl : wl.length = 64 := by rw [hw,schedule_length]
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s.sp + 176#64) wl hl st0 64 0 b F _ _
    rfl (by decide) bp br ba b3 (by rw [b4,asp]) b14 rb ?_)
  · rw [arr48_eq, cellsO_enc32, hw];simp only [Nat.mul_zero,BitVec.add_zero];ac_rfl
  intro t tp tr ta ts rt t6 t2 kt
  have k : KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5] s t :=
    ((ka.toV.mono (by decide)).trans (kb.toV.mono (by decide))).trans (kt.mono (by decide))
  refine SepWP.weaken_pre ?_ (next t (rounds wl st0 64) tp tr ta (ts.trans (bsp.trans asp))
    (by rw [hw]) rt (cb.of_keep kt) t6 t2 k)
  rw [cellsO_enc32]
  simp only [Nat.mul_zero,BitVec.add_zero]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := s.sp + 176#64)
    (by rw [enc32_length,hl] : (enc32 wl).length = 256)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
