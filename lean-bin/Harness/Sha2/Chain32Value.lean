import Harness.Sha2.Chain32Deliver
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude

theorem G_length (st : List (BitVec 32)) (P q : List (BitVec 8)) (t r : Nat) :
    (G st P q t (r + 1)).length = 32 := by
  rw [G_succ_last]; exact hstep_length _ _ _ _

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
theorem runValue (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (bp c3 c5 a iv len : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (w0 w1 w2 w3 w4 w5 w6 w7 ts ew : BitVec 32) (u : Local) (hne : ew.ule ts = false)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226ccc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hkw23 : s.readReg64 (.gpr 23#5) = 0x200708#64) (hkw24 : s.readReg64 (.gpr 24#5) = (s.sp + 432#64))
    (hx7 : s.readReg64 (.gpr 7#5) = a)
    (hx1 : s.readReg64 (.gpr 1#5) = iv)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (b19 ++ b18 ++ b17 ++ b16))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (b43 ++ b42 ++ b41 ++ b40))
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (b47 ++ b46 ++ b45 ++ b44))
    (hx13 : s.readReg64 (.gpr 13#5) = BitVec.setWidth 64 (b51 ++ b50 ++ b49 ++ b48))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (b55 ++ b54 ++ b53 ++ b52))
    (next : ∀ sf : State, sf.pc = (if iv + 1#64 = len then 0x2270a8#64 else 0x226b3c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 12#5) = bp →
      sf.readReg64 (.gpr 1#5) = iv + 1#64 →
      sf.readReg64 (.gpr 3#5) = c3 →
      sf.readReg64 (.gpr 5#5) = c5 →
      Chain16.KeepRegs8 [23#5, 24#5] s sf → ∀ z : Local,
      SepWP Harness.Text.textProg target sf
        (CMem s.sp bp c3 c5 len w0 w1 w2 w3 w4 w5 w6 w7 z ∗ (a ↦ₛ (citer [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] ts.toNat ew.toNat)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (CMem s.sp bp c3 c5 len w0 w1 w2 w3 w4 w5 w6 w7 ({ u with v152 := (b27 ++ b26 ++ b25 ++ b24), v68 := (b31 ++ b30 ++ b29 ++ b28), v140 := (b35 ++ b34 ++ b33 ++ b32), v104 := (b39 ++ b38 ++ b37 ++ b36), v144 := ew, v700 := ts }) ∗ (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗
       ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗
       ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗
       ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗
       ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗
       ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗
       ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗
       ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗
       ((a + 39#64) ↦₈ b39) ∗ ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗
       ((a + 42#64) ↦₈ b42) ∗ ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗
       ((a + 45#64) ↦₈ b45) ∗ ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗
       ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗
       ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗
       ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗
       ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗
       ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗
       ((a + 63#64) ↦₈ b63) ∗ F) post := by
  have lt : ts.toNat < ew.toNat := by
    simp only [BitVec.ule,decide_eq_false_iff_not,Nat.not_le] at hne
    exact hne
  let r := ew.toNat - ts.toNat - 1
  have eq : ts.toNat + r + 1 = ew.toNat := by unfold r;omega
  have he := ew.isLt
  have ht : BitVec.ofNat 32 ts.toNat = ts := by simp
  have endt : BitVec.ofNat 32 ew.toNat = ew := by simp
  refine Sched.pre_eq ?_ (active s a iv b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 ts u.v108 u.v696 u.v156 u.v112 u.v120 u.v40 u.v48 u.v160 u.v168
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
       ((s.sp + 144#64) ↦₃₂ ew) ∗
       ((s.sp + 148#64) ↦₃₂ u.v148) ∗
       ((s.sp + 16#64) ↦₆₄ bp) ∗
       ((s.sp + 24#64) ↦₆₄ c3) ∗
       ((s.sp + 32#64) ↦₆₄ c5) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗
       ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗
       ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗
       ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗
       ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗
       ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗
       ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗
       ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗
       ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗ ((a + 42#64) ↦₈ b42) ∗
       ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗ ((a + 45#64) ↦₈ b45) ∗
       ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗ ((a + 48#64) ↦₈ b48) ∗
       ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗ ((a + 51#64) ↦₈ b51) ∗
       ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗ ((a + 54#64) ↦₈ b54) ∗
       ((a + 55#64) ↦₈ b55) ∗ F)
    _ _ hpc hrun hal hx7 hx1 hx28 hx26 hx20 hx11 hx13 hx6 ?_)
  · simp only [CMem]; frame_perm
  intro s1 p1 r1 al1 sp1 act j0 j1 j2 j3 j4 j5 j6 d8 k1
  have hq : Qregs s1 b54 b55 [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53] := by
    simp only [Qregs,List.getElem!_cons_zero,List.getElem!_cons_succ]
    exact ⟨0#16,j0, j1, j2, j3, j4, j5, j6⟩
  have loop := iloop hms hmc w0 w1 w2 w3 w4 w5 w6 w7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]
    (b0 ++ b1 ++ b2 ++ b3) (b4 ++ b5 ++ b6 ++ b7) (b8 ++ b9 ++ b10 ++ b11) (b12 ++ b13 ++ b14 ++ b15) (b56 ++ b57 ++ b58 ++ b59) (b60 ++ b61 ++ b62 ++ b63) b16 b17 b54 b55
    (fun t q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 ht' => bw_blk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 t ht' q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31) ew.toNat he
    r ts.toNat [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53] s1 (b39 ++ b38 ++ b37 ++ b36) (b35 ++ b34 ++ b33 ++ b32) u.v148 (b27 ++ b26 ++ b25 ++ b24) ts
  simp only [ht,endt] at loop
  refine Sched.pre_eq ?_ (loop (((s.sp + 16#64) ↦₆₄ bp) ∗
       ((s.sp + 24#64) ↦₆₄ c3) ∗
       ((s.sp + 32#64) ↦₆₄ c5) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗
       ((s.sp + 40#64) ↦₆₄ a) ∗
       ((s.sp + 48#64) ↦₆₄ iv) ∗
       ((s.sp + 160#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 168#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 68#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗ (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗
       ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗
       ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗
       ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗
       ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗
       ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗
       ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗
       ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗
       ((a + 39#64) ↦₈ b39) ∗ ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗
       ((a + 42#64) ↦₈ b42) ∗ ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗
       ((a + 45#64) ↦₈ b45) ∗ ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗
       ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗
       ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗
       ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗
       ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗
       ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗
       ((a + 63#64) ↦₈ b63) ∗ F) target post
    eq rfl p1 r1 al1 (by rw [k1.1 23#5 (by decide),hkw23]) (by rw [k1.1 24#5 (by decide),hkw24,sp1]) d8 act hq ?_)
  · simp only [IMem,sp1,List.getElem!_cons_zero,List.getElem!_cons_succ]; frame_perm
  intro s2 p2 r2 al2 sp2 qr hat k2 last
  let Z := G [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53] ts.toNat (r+1)
  have v : (citer [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] ts.toNat ew.toNat) = blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] (ts.toNat+r) Z := by
    rw [← eq, citer_eq _ _ rfl _ _ _ rfl rfl rfl]
    rfl
  refine Sched.pre_eq ?_ (deliver s2 bp c3 c5 a iv len b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63
    w0 w1 w2 w3 w4 w5 w6 w7 ew last (ts.toNat+r) (by omega) Z (G_length _ _ _ _ _)
    F target post p2 r2 al2 qr hat ?_)
  · simp only [Z,sp2,sp1]
  intro sf pc run al sp g12 g1 g3 g5 k3 z
  rw [v] at next
  rw [sp2,sp1]
  exact next sf pc run al (sp.trans (sp2.trans sp1)) g12 g1 g3 g5
    (Chain16.KeepRegs8.transV k1 (k2.trans k3)) z

end Harness.Sha2.Chain32
