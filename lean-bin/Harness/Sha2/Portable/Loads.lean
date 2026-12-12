/- Load the block with sixteen LDR W instructions (including register
offset addressing), rule out every bounds failure and reverse the bytes. -/
import Harness.Sha2.Portable.Extend
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.Portable

arm64_proof_prelude

theorem rev4 (a b c d : BitVec 8) :
    BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 (a ++ b ++ c ++ d))) = d ++ c ++ b ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, Harness.Adrs.rev32_64_getLsbD, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp)
  omega

set_option maxHeartbeats 80000000 in
/-- The 105 instructions of loads and stores, cell by cell. -/
theorem load_cells (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 64 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2347dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 off)
    (hx0 : s.readReg64 (.gpr 0#5) = data)
    (hnext : ∀ s' : State, s'.pc = 0x234980#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 10#5) = s.sp → s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 * 0) →
      KeepRegs schedKeep s s' →
      SepWP Harness.Text.textProg target s'
      (((data + BitVec.ofNat 64 off) ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)) ∗
       ((data + BitVec.ofNat 64 off + 4#64) ↦₃₂ (b7 ++ b6 ++ b5 ++ b4)) ∗
       ((data + BitVec.ofNat 64 off + 8#64) ↦₃₂ (b11 ++ b10 ++ b9 ++ b8)) ∗
       ((data + BitVec.ofNat 64 off + 12#64) ↦₃₂ (b15 ++ b14 ++ b13 ++ b12)) ∗
       ((data + BitVec.ofNat 64 off + 16#64) ↦₃₂ (b19 ++ b18 ++ b17 ++ b16)) ∗
       ((data + BitVec.ofNat 64 off + 20#64) ↦₃₂ (b23 ++ b22 ++ b21 ++ b20)) ∗
       ((data + BitVec.ofNat 64 off + 24#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((data + BitVec.ofNat 64 off + 28#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((data + BitVec.ofNat 64 off + 32#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((data + BitVec.ofNat 64 off + 36#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((data + BitVec.ofNat 64 off + 40#64) ↦₃₂ (b43 ++ b42 ++ b41 ++ b40)) ∗
       ((data + BitVec.ofNat 64 off + 44#64) ↦₃₂ (b47 ++ b46 ++ b45 ++ b44)) ∗
       ((data + BitVec.ofNat 64 off + 48#64) ↦₃₂ (b51 ++ b50 ++ b49 ++ b48)) ∗
       ((data + BitVec.ofNat 64 off + 52#64) ↦₃₂ (b55 ++ b54 ++ b53 ++ b52)) ∗
       ((data + BitVec.ofNat 64 off + 56#64) ↦₃₂ (b59 ++ b58 ++ b57 ++ b56)) ∗
       ((data + BitVec.ofNat 64 off + 60#64) ↦₃₂ (b63 ++ b62 ++ b61 ++ b60)) ∗
       ((s.sp) ↦₃₂ (b0 ++ b1 ++ b2 ++ b3)) ∗ ((s.sp + 4#64) ↦₃₂ (b4 ++ b5 ++ b6 ++ b7)) ∗ ((s.sp + 8#64) ↦₃₂ (b8 ++ b9 ++ b10 ++ b11)) ∗ ((s.sp + 12#64) ↦₃₂ (b12 ++ b13 ++ b14 ++ b15)) ∗ ((s.sp + 16#64) ↦₃₂ (b16 ++ b17 ++ b18 ++ b19)) ∗ ((s.sp + 20#64) ↦₃₂ (b20 ++ b21 ++ b22 ++ b23)) ∗ ((s.sp + 24#64) ↦₃₂ (b24 ++ b25 ++ b26 ++ b27)) ∗ ((s.sp + 28#64) ↦₃₂ (b28 ++ b29 ++ b30 ++ b31)) ∗ ((s.sp + 32#64) ↦₃₂ (b32 ++ b33 ++ b34 ++ b35)) ∗ ((s.sp + 36#64) ↦₃₂ (b36 ++ b37 ++ b38 ++ b39)) ∗ ((s.sp + 40#64) ↦₃₂ (b40 ++ b41 ++ b42 ++ b43)) ∗ ((s.sp + 44#64) ↦₃₂ (b44 ++ b45 ++ b46 ++ b47)) ∗ ((s.sp + 48#64) ↦₃₂ (b48 ++ b49 ++ b50 ++ b51)) ∗ ((s.sp + 52#64) ↦₃₂ (b52 ++ b53 ++ b54 ++ b55)) ∗ ((s.sp + 56#64) ↦₃₂ (b56 ++ b57 ++ b58 ++ b59)) ∗ ((s.sp + 60#64) ↦₃₂ (b60 ++ b61 ++ b62 ++ b63)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((data + BitVec.ofNat 64 off) ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)) ∗
       ((data + BitVec.ofNat 64 off + 4#64) ↦₃₂ (b7 ++ b6 ++ b5 ++ b4)) ∗
       ((data + BitVec.ofNat 64 off + 8#64) ↦₃₂ (b11 ++ b10 ++ b9 ++ b8)) ∗
       ((data + BitVec.ofNat 64 off + 12#64) ↦₃₂ (b15 ++ b14 ++ b13 ++ b12)) ∗
       ((data + BitVec.ofNat 64 off + 16#64) ↦₃₂ (b19 ++ b18 ++ b17 ++ b16)) ∗
       ((data + BitVec.ofNat 64 off + 20#64) ↦₃₂ (b23 ++ b22 ++ b21 ++ b20)) ∗
       ((data + BitVec.ofNat 64 off + 24#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((data + BitVec.ofNat 64 off + 28#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((data + BitVec.ofNat 64 off + 32#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((data + BitVec.ofNat 64 off + 36#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((data + BitVec.ofNat 64 off + 40#64) ↦₃₂ (b43 ++ b42 ++ b41 ++ b40)) ∗
       ((data + BitVec.ofNat 64 off + 44#64) ↦₃₂ (b47 ++ b46 ++ b45 ++ b44)) ∗
       ((data + BitVec.ofNat 64 off + 48#64) ↦₃₂ (b51 ++ b50 ++ b49 ++ b48)) ∗
       ((data + BitVec.ofNat 64 off + 52#64) ↦₃₂ (b55 ++ b54 ++ b53 ++ b52)) ∗
       ((data + BitVec.ofNat 64 off + 56#64) ↦₃₂ (b59 ++ b58 ++ b57 ++ b56)) ∗
       ((data + BitVec.ofNat 64 off + 60#64) ↦₃₂ (b63 ++ b62 ++ b61 ++ b60)) ∗
       ((s.sp) ↦₃₂ w0) ∗ ((s.sp + 4#64) ↦₃₂ w1) ∗ ((s.sp + 8#64) ↦₃₂ w2) ∗ ((s.sp + 12#64) ↦₃₂ w3) ∗ ((s.sp + 16#64) ↦₃₂ w4) ∗ ((s.sp + 20#64) ↦₃₂ w5) ∗ ((s.sp + 24#64) ↦₃₂ w6) ∗ ((s.sp + 28#64) ↦₃₂ w7) ∗ ((s.sp + 32#64) ↦₃₂ w8) ∗ ((s.sp + 36#64) ↦₃₂ w9) ∗ ((s.sp + 40#64) ↦₃₂ w10) ∗ ((s.sp + 44#64) ↦₃₂ w11) ∗ ((s.sp + 48#64) ↦₃₂ w12) ∗ ((s.sp + 52#64) ↦₃₂ w13) ∗ ((s.sp + 56#64) ↦₃₂ w14) ∗ ((s.sp + 60#64) ↦₃₂ w15) ∗ F) post := by
  have hcode := schedule_hasCode
  have u4 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 4#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u8 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 8#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u12 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 12#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u16 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 16#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u20 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 20#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u24 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u28 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 28#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u32 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 32#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u36 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 36#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u40 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 40#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u44 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 44#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u48 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 48#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u52 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 52#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u56 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 56#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u60 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 60#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u64 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 64#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 105
  simp only [rev4]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The loads phase over byte lists: `blk` is `data[off .. off+64]`, `ys` the first 64 stack bytes. -/
theorem read_block (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 64 ≤ len) (hlen : len < 2 ^ 64)
    (blk ys : List (BitVec 8)) (hb : blk.length = 64) (hy : ys.length = 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2347dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 off)
    (hx0 : s.readReg64 (.gpr 0#5) = data)
    (hnext : ∀ s' : State, s'.pc = 0x234980#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 10#5) = s.sp → s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 * 0) →
      KeepRegs schedKeep s s' →
      SepWP Harness.Text.textProg target s'
        (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (s.sp ↦ₛ enc32 (Spec.SHA256.blockWords blk)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (s.sp ↦ₛ ys) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, rfl⟩ := list64 blk hb
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57, y58, y59, y60, y61, y62, y63, rfl⟩ := list64 ys hy
  rw [enc32_bytes y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62 y63, words16, enc32_bytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63, words16 (data + BitVec.ofNat 64 off)]
  simp only [sepConj_assoc]
  refine load_cells s data off len hoff hlen b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 (y3 ++ y2 ++ y1 ++ y0) (y7 ++ y6 ++ y5 ++ y4) (y11 ++ y10 ++ y9 ++ y8) (y15 ++ y14 ++ y13 ++ y12) (y19 ++ y18 ++ y17 ++ y16) (y23 ++ y22 ++ y21 ++ y20) (y27 ++ y26 ++ y25 ++ y24) (y31 ++ y30 ++ y29 ++ y28) (y35 ++ y34 ++ y33 ++ y32) (y39 ++ y38 ++ y37 ++ y36) (y43 ++ y42 ++ y41 ++ y40) (y47 ++ y46 ++ y45 ++ y44) (y51 ++ y50 ++ y49 ++ y48) (y55 ++ y54 ++ y53 ++ y52) (y59 ++ y58 ++ y57 ++ y56) (y63 ++ y62 ++ y61 ++ y60) F target post hpc hrun hal hx1 hx2 hx0 ?_
  intro s' h1 h2 h3 h4 h5 h6 h7
  have hn := hnext s' h1 h2 h3 h4 h5 h6 h7
  rw [blockWords64, words16, enc32_bytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63, words16 (data + BitVec.ofNat 64 off)] at hn
  simpa only [sepConj_assoc] using hn

end Harness.Sha2.Portable
