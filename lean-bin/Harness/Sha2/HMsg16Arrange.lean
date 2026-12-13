import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16PackA
import Harness.Sha2.HMsg16PackB
import Harness.Sha2.HMsg16Rounds
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
theorem arrange (s : State) (pr ps pk pm : BitVec 64) (r seed root head : List (BitVec 8))
    (hr : r.length = 16) (hs : seed.length = 16) (hk : root.length = 16) (hhead : head.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215de4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = pr)
    (x27 : s.readReg64 (.gpr 27#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 240#64))
    (next : ∀ t : State, t.pc = 0x216074#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 26#5) = (s.sp + 240#64) →
      t.readReg64 (.gpr 8#5) = 48#64 →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 16#64) 64 ∗
       cellsO (s.sp + 176#64) 0 (arr (Spec.SHA256.blockWords (r ++ seed ++ root ++ head)) 0) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ head) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 64 ∗
       memRegion (s.sp + 176#64) 64 ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ head) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,rfl⟩ := SeedCtx16.seed16 r hr
  obtain ⟨b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,rfl⟩ := SeedCtx16.seed16 seed hs
  obtain ⟨b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47,rfl⟩ := SeedCtx16.seed16 root hk
  obtain ⟨b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63,rfl⟩ := SeedCtx16.seed16 head hhead
  have ea : [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ [b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47] ++ [b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] := rfl
  rw [ea] at next
  rw [memRegion_split' (b := (s.sp + 16#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 216#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun v7 => ?_
  refine SepWP.exists_elim fun v6 => ?_
  refine SepWP.exists_elim fun v5 => ?_
  refine SepWP.exists_elim fun v4 => ?_
  refine SepWP.exists_elim fun v3 => ?_
  refine SepWP.exists_elim fun v2 => ?_
  refine SepWP.exists_elim fun v1 => ?_
  refine SepWP.exists_elim fun v0 => ?_
  refine SepWP.exists_elim fun u7 => ?_
  refine SepWP.exists_elim fun u6 => ?_
  refine SepWP.exists_elim fun u5 => ?_
  refine SepWP.exists_elim fun u4 => ?_
  refine SepWP.exists_elim fun u3 => ?_
  refine SepWP.exists_elim fun u2 => ?_
  refine SepWP.exists_elim fun u1 => ?_
  refine SepWP.exists_elim fun u0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (loadFirst s pr ps pk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 u0 u1 u2 u3 v0 v1
    ((pk ↦ₛ [b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47]) ∗
       (pm ↦ₛ [b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]) ∗
     ((s.sp + 48#64) ↦₆₄ u4) ∗
       ((s.sp + 56#64) ↦₆₄ u5) ∗
       ((s.sp + 64#64) ↦₆₄ u6) ∗
       ((s.sp + 72#64) ↦₆₄ u7) ∗
     ((s.sp + 192#64) ↦₆₄ v2) ∗
       ((s.sp + 200#64) ↦₆₄ v3) ∗
       ((s.sp + 208#64) ↦₆₄ v4) ∗
       ((s.sp + 216#64) ↦₆₄ v5) ∗
       ((s.sp + 224#64) ↦₆₄ v6) ∗
       ((s.sp + 232#64) ↦₆₄ v7) ∗
     ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗
     F)
    target post hpc hrun hal x28 x27 x25 ?_)
  · frame_perm
  intro a ap ar aa asp a9 ka z0 z1 z2 z3 w0 w1 hw0 hw1 hz2 hz3
  subst hw0 hw1 hz2 hz3
  refine Harness.Sha2.Sched.pre_eq ?_ (loadLast a pk pm b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 u4 u5 u6 u7 v2 v3 v4 v5 v6 v7
    ((pr ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       (ps ↦ₛ [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
     ((s.sp + 16#64) ↦₆₄ z0) ∗
       ((s.sp + 24#64) ↦₆₄ z1) ∗
     ((s.sp + 176#64) ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
       ((s.sp + 184#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗
     ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗
     F)
    target post ap ar aa a9 ((ka.1 25#5 (by decide)).trans x25) ((ka.1 23#5 (by decide)).trans x23) ?_)
  · rw [asp];frame_perm
  intro t tp tr ta ts t8 kt z4 z5 z6 z7 w2 w3 w4 w5 w6 w7 hw2 hw3 hw4 hw5 hw6 hw7
  subst hw2 hw3 hw4 hw5 hw6 hw7
  have k : KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5, 26#5] s t := (ka.mono (by decide)).trans kt
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans asp) ((k.1 26#5 (by decide)).trans x26) t8 (k.mono (by decide)))
  rw [asWords,asp]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 16#64) z0)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 24#64) z1)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 32#64) (SeedCtx16.le8 b16 b17 b18 b19 b20 b21 b22 b23))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 40#64) (SeedCtx16.le8 b24 b25 b26 b27 b28 b29 b30 b31))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 48#64) z4)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 56#64) z5)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 64#64) z6)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 72#64) z7)
  rw [memRegion_split' (b := (s.sp + 16#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
