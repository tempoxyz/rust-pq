import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16DRun
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

private theorem isolate0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 0 32 = (b3 ++ b2 ++ b1 ++ b0) := by bv_slice

private theorem isolate4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 32 32 = (b7 ++ b6 ++ b5 ++ b4) := by bv_slice

private theorem isolate8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 64 32 = (b11 ++ b10 ++ b9 ++ b8) := by bv_slice

private theorem isolate12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 96 32 = (b15 ++ b14 ++ b13 ++ b12) := by bv_slice

private theorem four (a b c d : BitVec 8) :
    ((d ++ c ++ b ++ a) &&& 255#32) <<< 24 |||
      (((d ++ c ++ b ++ a) >>> 8) &&& 255#32) <<< 16 |||
      (((d ++ c ++ b ++ a) >>> 16) &&& 255#32) <<< 8 |||
      (((d ++ c ++ b ++ a) >>> 24) &&& 255#32) = a ++ b ++ c ++ d := by bv_slice
set_option maxHeartbeats 24000000 in
theorem digestWords (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) (z688 z696 z704 z712 z720 : BitVec 64)
    (z728 z732 z736 z740 z744 z748 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215acc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 752#64))
    (next : ∀ t : State, t.pc = 0x215b04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = (s.sp + 752#64) →
      t.readReg64 (.gpr 8#5) = 48#64 → KeepRegsV [22#5, 29#5, 28#5, 25#5, 26#5, 23#5, 27#5, 24#5, 21#5] s t →
      ∀ w688 w696 w704 w712 : BitVec 64,
      w688 = ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3)) →
      w696 = ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11)) →
      w704 = ((b20 ++ b21 ++ b22 ++ b23) ++ (b16 ++ b17 ++ b18 ++ b19)) →
      w712 = ((b28 ++ b29 ++ b30 ++ b31) ++ (b24 ++ b25 ++ b26 ++ b27)) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 144#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 152#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 160#64) ↦₆₄ (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16)) ∗
       ((s.sp + 168#64) ↦₆₄ (b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 688#64) ↦₆₄ w688) ∗
       ((s.sp + 696#64) ↦₆₄ w696) ∗
       ((s.sp + 704#64) ↦₆₄ w704) ∗
       ((s.sp + 712#64) ↦₆₄ w712) ∗
       ((s.sp + 720#64) ↦₆₄ 0x80000000#64) ∗
       ((s.sp + 728#64) ↦₃₂ 0#32) ∗
       ((s.sp + 732#64) ↦₃₂ 0#32) ∗
       ((s.sp + 736#64) ↦₃₂ 0#32) ∗
       ((s.sp + 740#64) ↦₃₂ 0#32) ∗
       ((s.sp + 744#64) ↦₃₂ 0#32) ∗
       ((s.sp + 748#64) ↦₃₂ 768#32) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 144#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 152#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 160#64) ↦₆₄ (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16)) ∗
       ((s.sp + 168#64) ↦₆₄ (b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 688#64) ↦₆₄ z688) ∗
       ((s.sp + 696#64) ↦₆₄ z696) ∗
       ((s.sp + 704#64) ↦₆₄ z704) ∗
       ((s.sp + 712#64) ↦₆₄ z712) ∗
       ((s.sp + 720#64) ↦₆₄ z720) ∗
       ((s.sp + 728#64) ↦₃₂ z728) ∗
       ((s.sp + 732#64) ↦₃₂ z732) ∗
       ((s.sp + 736#64) ↦₃₂ z736) ∗
       ((s.sp + 740#64) ↦₃₂ z740) ∗
       ((s.sp + 744#64) ↦₃₂ z744) ∗
       ((s.sp + 748#64) ↦₃₂ z748) ∗ F) post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 14
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm,x20]
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  all_goals
    clear next hcode hrun hpc hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp only [List.forIn_cons, List.forIn_nil, pure_bind, bind_pure, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
    try simp only [show ∀ n (v : BitVec n), (pure v : Id (BitVec n)) = v from fun _ _ => rfl]
    try simp only [BitVec.shiftLeft_zero,BitVec.ushiftRight_zero,BitVec.zero_or]
    have ex0 : BitVec.extractLsb' (n := 128) 0 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b3 ++ b2 ++ b1 ++ b0) := isolate0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    have ex4 : BitVec.extractLsb' (n := 128) 32 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b7 ++ b6 ++ b5 ++ b4) := isolate4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    have ex8 : BitVec.extractLsb' (n := 128) 64 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b11 ++ b10 ++ b9 ++ b8) := isolate8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    have ex12 : BitVec.extractLsb' (n := 128) 96 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b15 ++ b14 ++ b13 ++ b12) := isolate12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    have ex16 : BitVec.extractLsb' (n := 128) 0 32 ((b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24) ++ (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16)) = (b19 ++ b18 ++ b17 ++ b16) := isolate0 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    have ex20 : BitVec.extractLsb' (n := 128) 32 32 ((b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24) ++ (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16)) = (b23 ++ b22 ++ b21 ++ b20) := isolate4 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    have ex24 : BitVec.extractLsb' (n := 128) 64 32 ((b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24) ++ (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16)) = (b27 ++ b26 ++ b25 ++ b24) := isolate8 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    have ex28 : BitVec.extractLsb' (n := 128) 96 32 ((b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24) ++ (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16)) = (b31 ++ b30 ++ b29 ++ b28) := isolate12 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    simp only [ex0,ex4,ex8,ex12,ex16,ex20,ex24,ex28,four]
    clear ex0 ex4 ex8 ex12 ex16 ex20 ex24 ex28
    clear x20
    bv_slice

end Harness.Sha2.PrfMsg16
