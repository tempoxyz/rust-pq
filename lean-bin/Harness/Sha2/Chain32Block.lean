import Harness.Sha2.Chain32Value
import Harness.Sha2.Chain16Outer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
/-- One outer iteration, including an arbitrary empty or reversed counter range. -/
theorem oneBlock (hms : MemsetOk) (hmc : MemcpyOk) (rs re : Bool)
    (s : State) (bp c3 c5 a iv len : BitVec 64)
    (B : List (BitVec 8)) (hB : B.length = 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 ts ew : BitVec 32) (u : Local)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226b3c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hkw23 : s.readReg64 (.gpr 23#5) = 0x200708#64) (hkw24 : s.readReg64 (.gpr 24#5) = (s.sp + 432#64))
    (o12 : s.readReg64 (.gpr 12#5) = bp) (o1 : s.readReg64 (.gpr 1#5) = iv) (o3 : s.readReg64 (.gpr 3#5) = c3) (o5 : s.readReg64 (.gpr 5#5) = c5) (ha : bp + iv <<< 6 = a)
    (next : ∀ sf : State, sf.pc = (if iv + 1#64 = len then 0x2270a8#64 else 0x226b3c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 12#5) = bp →
      sf.readReg64 (.gpr 1#5) = iv + 1#64 →
      sf.readReg64 (.gpr 3#5) = c3 →
      sf.readReg64 (.gpr 5#5) = c5 →
      Chain16.KeepRegs8 [23#5, 24#5] s sf → ∀ z : Local,
      SepWP Harness.Text.textProg target sf
        (CMem s.sp bp c3 c5 len w0 w1 w2 w3 w4 w5 w6 w7 z ∗ (a ↦ₛ (citer [w0, w1, w2, w3, w4, w5, w6, w7] B ts.toNat ew.toNat)) ∗ lim rs (c3 + iv <<< 2) ts ∗ lim re (c5 + iv <<< 2) ew ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (CMem s.sp bp c3 c5 len w0 w1 w2 w3 w4 w5 w6 w7 u ∗ (a ↦ₛ B) ∗ lim rs (c3 + iv <<< 2) ts ∗ lim re (c5 + iv <<< 2) ew ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, rfl⟩ := list64 B hB
  rw [Chain16.pts64]
  refine Sched.pre_eq ?_ (startBlock rs re s bp c3 c5 iv a b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 ts ew u.v152 u.v68 u.v140 u.v104 u.v144 u.v700
    (memRegion (s.sp + 176#64) 256 ∗
       memRegion (s.sp + 432#64) 256 ∗
       KTab ∗
       ((s.sp + 72#64) ↦₃₂ w1) ∗
       ((s.sp + 76#64) ↦₃₂ w2) ∗
       ((s.sp + 80#64) ↦₃₂ w3) ∗
       ((s.sp + 84#64) ↦₃₂ w5) ∗
       ((s.sp + 88#64) ↦₃₂ w6) ∗
       ((s.sp + 92#64) ↦₃₂ w7) ∗
       ((s.sp + 96#64) ↦₃₂ w0) ∗
       ((s.sp + 100#64) ↦₃₂ w4) ∗
       ((s.sp + 108#64) ↦₃₂ u.v108) ∗
       ((s.sp + 148#64) ↦₃₂ u.v148) ∗
       ((s.sp + 156#64) ↦₃₂ u.v156) ∗
       ((s.sp + 696#64) ↦₃₂ u.v696) ∗
       ((s.sp + 40#64) ↦₆₄ u.v40) ∗
       ((s.sp + 48#64) ↦₆₄ u.v48) ∗
       ((s.sp + 112#64) ↦₆₄ u.v112) ∗
       ((s.sp + 120#64) ↦₆₄ u.v120) ∗
       ((s.sp + 160#64) ↦₆₄ u.v160) ∗
       ((s.sp + 168#64) ↦₆₄ u.v168) ∗
       ((s.sp + 16#64) ↦₆₄ bp) ∗
       ((s.sp + 24#64) ↦₆₄ c3) ∗
       ((s.sp + 32#64) ↦₆₄ c5) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗ (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗
       ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗
       ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗
       ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63) ∗ F) _ _ hpc hrun hal o12 o1 o3 o5 ha ?_)
  · simp only [CMem,BitVec.add_zero]; frame_perm
  intro t pc run al sp g7 g1 g2 g3 g5 g9 g8 g28 g26 g20 g11 g13 g6 k
  by_cases h : ew.ule ts = true
  · rw [ite_eq_left h] at pc
    let z := { u with v152 := (b27 ++ b26 ++ b25 ++ b24), v68 := (b31 ++ b30 ++ b29 ++ b28), v140 := (b35 ++ b34 ++ b33 ++ b32), v104 := (b39 ++ b38 ++ b37 ++ b36), v144 := ew, v700 := ts, v148 := (b19 ++ b18 ++ b17 ++ b16) }
    refine Sched.pre_eq ?_ (skipped t bp c3 c5 a iv len b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 ts ew u.v148
      (memRegion (s.sp + 176#64) 256 ∗
       memRegion (s.sp + 432#64) 256 ∗
       KTab ∗
       ((s.sp + 72#64) ↦₃₂ w1) ∗
       ((s.sp + 76#64) ↦₃₂ w2) ∗
       ((s.sp + 80#64) ↦₃₂ w3) ∗
       ((s.sp + 84#64) ↦₃₂ w5) ∗
       ((s.sp + 88#64) ↦₃₂ w6) ∗
       ((s.sp + 92#64) ↦₃₂ w7) ∗
       ((s.sp + 96#64) ↦₃₂ w0) ∗
       ((s.sp + 100#64) ↦₃₂ w4) ∗
       ((s.sp + 108#64) ↦₃₂ u.v108) ∗
       ((s.sp + 156#64) ↦₃₂ u.v156) ∗
       ((s.sp + 696#64) ↦₃₂ u.v696) ∗
       ((s.sp + 40#64) ↦₆₄ u.v40) ∗
       ((s.sp + 48#64) ↦₆₄ u.v48) ∗
       ((s.sp + 112#64) ↦₆₄ u.v112) ∗
       ((s.sp + 120#64) ↦₆₄ u.v120) ∗
       ((s.sp + 160#64) ↦₆₄ u.v160) ∗
       ((s.sp + 168#64) ↦₆₄ u.v168) ∗
       ((s.sp + 16#64) ↦₆₄ bp) ∗
       ((s.sp + 24#64) ↦₆₄ c3) ∗
       ((s.sp + 32#64) ↦₆₄ c5) ∗ lim rs (c3 + iv <<< 2) ts ∗ lim re (c5 + iv <<< 2) ew ∗ (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗
       ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗
       ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗
       ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63) ∗ F)
      _ _ pc run al g7 g1 g2 g3 g5 g9 g8 g28 g26 g20 g11 g13 g6 ?_)
    · rw [sp]; frame_perm
    intro sf pc' run' al' sp' r12 r1 r3 r5 kp
    have le : ew.toNat ≤ ts.toNat := by simpa only [BitVec.ule,decide_eq_true_eq] using h
    refine Sched.pre_eq ?_ (next sf pc' run' al' (sp'.trans sp) r12 r1 r3 r5
      (Chain16.KeepRegsV.to8 (k.trans kp)) z)
    rw [citer_empty _ _ _ _ le, Chain16.pts64]
    simp only [CMem,z,sp,BitVec.add_zero]; frame_perm
  · rw [ite_eq_right h] at pc
    refine Sched.pre_eq ?_ (runValue hms hmc t bp c3 c5 a iv len b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63
      w0 w1 w2 w3 w4 w5 w6 w7 ts ew u (by simpa using h) (lim rs (c3 + iv <<< 2) ts ∗ lim re (c5 + iv <<< 2) ew ∗ F)
      _ _ pc run al (by rw [k.1 23#5 (by decide),hkw23]) (by rw [k.1 24#5 (by decide),hkw24,sp]) g7 g1 g28 g26 g20 g11 g13 g6 ?_)
    · simp only [sp,CMem]; frame_perm
    intro sf pc' run' al' sp' r12 r1 r3 r5 kp z
    rw [sp]
    exact next sf pc' run' al' (sp'.trans sp) r12 r1 r3 r5
      (Chain16.KeepRegs8.trans (Chain16.KeepRegsV.to8 k) kp) z

end Harness.Sha2.Chain32
