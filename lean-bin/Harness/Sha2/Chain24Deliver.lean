import Harness.Sha2.Chain24Loop
import Harness.Sha2.Chain24Finish
import Harness.Sha2.Chain24Skipped
import Harness.Sha2.Chain24Active
import Harness.Sha2.Chain16NBlk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude

/-- Scratch locations whose contents may change after each block. -/
structure Local where
  v88 : BitVec 32
  v92 : BitVec 32
  v140 : BitVec 32
  v144 : BitVec 32
  v148 : BitVec 32
  v152 : BitVec 32
  v156 : BitVec 32
  v24 : BitVec 64
  v32 : BitVec 64
  v96 : BitVec 64
  v104 : BitVec 64
  v112 : BitVec 64
  v120 : BitVec 64
  v160 : BitVec 64
  v168 : BitVec 64
  v176 : BitVec 64
  v184 : BitVec 64

def CMem (sp bp c3 c5 len : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) (u : Local) : SepProp :=
  memRegion (sp + 192#64) 256 ∗
       memRegion (sp + 448#64) 256 ∗
       KTab ∗
       ((sp + 56#64) ↦₃₂ w1) ∗
       ((sp + 60#64) ↦₃₂ w2) ∗
       ((sp + 64#64) ↦₃₂ w3) ∗
       ((sp + 68#64) ↦₃₂ w5) ∗
       ((sp + 72#64) ↦₃₂ w0) ∗
       ((sp + 76#64) ↦₃₂ w7) ∗
       ((sp + 80#64) ↦₃₂ w6) ∗
       ((sp + 84#64) ↦₃₂ w4) ∗
       ((sp + 88#64) ↦₃₂ u.v88) ∗
       ((sp + 92#64) ↦₃₂ u.v92) ∗
       ((sp + 140#64) ↦₃₂ u.v140) ∗
       ((sp + 144#64) ↦₃₂ u.v144) ∗
       ((sp + 148#64) ↦₃₂ u.v148) ∗
       ((sp + 152#64) ↦₃₂ u.v152) ∗
       ((sp + 156#64) ↦₃₂ u.v156) ∗
       ((sp + 24#64) ↦₆₄ u.v24) ∗
       ((sp + 32#64) ↦₆₄ u.v32) ∗
       ((sp + 96#64) ↦₆₄ u.v96) ∗
       ((sp + 104#64) ↦₆₄ u.v104) ∗
       ((sp + 112#64) ↦₆₄ u.v112) ∗
       ((sp + 120#64) ↦₆₄ u.v120) ∗
       ((sp + 160#64) ↦₆₄ u.v160) ∗
       ((sp + 168#64) ↦₆₄ u.v168) ∗
       ((sp + 176#64) ↦₆₄ u.v176) ∗
       ((sp + 184#64) ↦₆₄ u.v184) ∗
       ((sp + 8#64) ↦₆₄ c3) ∗
       ((sp + 16#64) ↦₆₄ len) ∗
       ((sp + 40#64) ↦₆₄ bp) ∗
       ((sp + 48#64) ↦₆₄ c5)

theorem blkOf_bytes (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (t : Nat) (ht : t < 2 ^ 32) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 : BitVec 8) :
    blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] t [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23] =
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, ((BitVec.ofNat 32 t).extractLsb' 24 8), ((BitVec.ofNat 32 t).extractLsb' 16 8), ((BitVec.ofNat 32 t).extractLsb' 8 8), ((BitVec.ofNat 32 t).extractLsb' 0 8), q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] := by
  have h4 : Spec.toByte t 4 = [(BitVec.ofNat 32 t).extractLsb' 24 8, (BitVec.ofNat 32 t).extractLsb' 16 8,
      (BitVec.ofNat 32 t).extractLsb' 8 8, (BitVec.ofNat 32 t).extractLsb' 0 8] := by
    have := SF256.toByte4 (BitVec.ofNat 32 t)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht] at this
  rw [blkOf,h4]
  rfl

set_option maxHeartbeats 16000000 in
/-- Return from a nonempty inner loop with the last value. All temporary
copies on the stack are accounted for by the next outer iteration. -/
theorem deliver (s : State) (bp c3 c5 a iv len : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) (w0 w1 w2 w3 w4 w5 w6 w7 ew last : BitVec 32)
    (m : Nat) (hm : m < 2 ^ 32) (q : List (BitVec 8)) (hq : q.length = 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x220084#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (ready : Qregs s b46 b47 q) (high : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (0#16 ++ ((BitVec.ofNat 32 m).extractLsb' 0 8) ++ 0#8))
    (next : ∀ sf : State, sf.pc = (if iv + 1#64 = len then 0x2200a8#64 else 0x21fb98#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 13#5) = bp →
      sf.readReg64 (.gpr 7#5) = iv + 1#64 →
      sf.readReg64 (.gpr 26#5) = c3 →
      sf.readReg64 (.gpr 2#5) = len →
      KeepRegsV [20#5, 23#5, 24#5] s sf → ∀ z : Local,
      SepWP Harness.Text.textProg target sf
        (CMem s.sp bp c3 c5 len w0 w1 w2 w3 w4 w5 w6 w7 z ∗ (a ↦ₛ (blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] m q)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (IMem s.sp (b0 ++ b1 ++ b2 ++ b3) (b4 ++ b5 ++ b6 ++ b7) (b8 ++ b9 ++ b10 ++ b11) (b12 ++ b13 ++ b14 ++ b15) (b48 ++ b49 ++ b50 ++ b51) (b52 ++ b53 ++ b54 ++ b55) (b56 ++ b57 ++ b58 ++ b59) (b60 ++ b61 ++ b62 ++ b63) b16 b17 w0 w1 w2 w3 w4 w5 w6 w7 ew (BitVec.setWidth 32 ((BitVec.ofNat 32 m).extractLsb' 8 8)) (((BitVec.ofNat 32 m).extractLsb' 16 8) ++ ((BitVec.ofNat 32 m).extractLsb' 24 8) ++ b17 ++ b16) (BitVec.ofNat 32 m) last q ∗ ((s.sp + 8#64) ↦₆₄ c3) ∗
       ((s.sp + 16#64) ↦₆₄ len) ∗
       ((s.sp + 40#64) ↦₆₄ bp) ∗
       ((s.sp + 48#64) ↦₆₄ c5) ∗
       ((s.sp + 24#64) ↦₆₄ a) ∗
       ((s.sp + 32#64) ↦₆₄ iv) ∗
       ((s.sp + 160#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 168#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 176#64) ↦₆₄ (b55 ++ b54 ++ b53 ++ b52 ++ b51 ++ b50 ++ b49 ++ b48)) ∗
       ((s.sp + 184#64) ↦₆₄ (b63 ++ b62 ++ b61 ++ b60 ++ b59 ++ b58 ++ b57 ++ b56)) ∗ (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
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
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, rfl⟩ := lenQ q hq
  obtain ⟨h16,h26, h21, h22, h4, h0, h17⟩ := ready
  simp only [List.getElem!_cons_zero,List.getElem!_cons_succ] at h26 h21 h22 h4 h0 h17
  let z : Local := ⟨BitVec.setWidth 32 ((BitVec.ofNat 32 m).extractLsb' 8 8), (0#16 ++ b17 ++ b16), ew, (((BitVec.ofNat 32 m).extractLsb' 16 8) ++ ((BitVec.ofNat 32 m).extractLsb' 24 8) ++ b17 ++ b16), (BitVec.ofNat 32 m), last, (q13 ++ q12 ++ q11 ++ q10), a, iv, ((b52 ++ b53 ++ b54 ++ b55) ++ (b48 ++ b49 ++ b50 ++ b51)), ((b60 ++ b61 ++ b62 ++ b63) ++ (b56 ++ b57 ++ b58 ++ b59)), ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3)), ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11)), (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0), (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8), (b55 ++ b54 ++ b53 ++ b52 ++ b51 ++ b50 ++ b49 ++ b48), (b63 ++ b62 ++ b61 ++ b60 ++ b59 ++ b58 ++ b57 ++ b56)⟩
  refine Sched.pre_eq ?_ (finishBlock s bp c3 c5 a iv len h16
    ((BitVec.ofNat 32 m).extractLsb' 8 8) ((BitVec.ofNat 32 m).extractLsb' 0 8) q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 b46 b47 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 (((BitVec.ofNat 32 m).extractLsb' 16 8) ++ ((BitVec.ofNat 32 m).extractLsb' 24 8) ++ b17 ++ b16)
    (memRegion (s.sp + 192#64) 256 ∗
       memRegion (s.sp + 448#64) 256 ∗
       KTab ∗
       ((s.sp + 56#64) ↦₃₂ w1) ∗
       ((s.sp + 60#64) ↦₃₂ w2) ∗
       ((s.sp + 64#64) ↦₃₂ w3) ∗
       ((s.sp + 68#64) ↦₃₂ w5) ∗
       ((s.sp + 72#64) ↦₃₂ w0) ∗
       ((s.sp + 76#64) ↦₃₂ w7) ∗
       ((s.sp + 80#64) ↦₃₂ w6) ∗
       ((s.sp + 84#64) ↦₃₂ w4) ∗
       ((s.sp + 92#64) ↦₃₂ (0#16 ++ b17 ++ b16)) ∗
       ((s.sp + 140#64) ↦₃₂ ew) ∗
       ((s.sp + 148#64) ↦₃₂ (BitVec.ofNat 32 m)) ∗
       ((s.sp + 152#64) ↦₃₂ last) ∗
       ((s.sp + 96#64) ↦₆₄ ((b52 ++ b53 ++ b54 ++ b55) ++ (b48 ++ b49 ++ b50 ++ b51))) ∗
       ((s.sp + 104#64) ↦₆₄ ((b60 ++ b61 ++ b62 ++ b63) ++ (b56 ++ b57 ++ b58 ++ b59))) ∗
       ((s.sp + 112#64) ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
       ((s.sp + 120#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗
       ((s.sp + 160#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 168#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 176#64) ↦₆₄ (b55 ++ b54 ++ b53 ++ b52 ++ b51 ++ b50 ++ b49 ++ b48)) ∗
       ((s.sp + 184#64) ↦₆₄ (b63 ++ b62 ++ b61 ++ b60 ++ b59 ++ b58 ++ b57 ++ b56)) ∗
       (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗
       ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗
       ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗
       ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗
       ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗
       ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗
       ((a + 63#64) ↦₈ b63) ∗
       F) _ _ hpc hrun hal high h26 h21 h22 h4 h0 h17 ?_)
  · simp only [IMem,List.getElem!_cons_zero,List.getElem!_cons_succ]
    frame_perm
  intro sf pc run al sp h13 h7 h26 h2 keep
  refine Sched.pre_eq ?_ (next sf pc run al sp h13 h7 h26 h2 keep z)
  rw [blkOf_bytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 m hm q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23,Chain16.pts64]
  simp only [CMem,z,BitVec.add_zero,Chain16.wb_d0,Chain16.wb_d8,Chain16.wb_d16,Chain16.wb_d24]
  frame_perm

end Harness.Sha2.Chain24
