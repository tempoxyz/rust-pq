import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Outer
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem replace48 (p : BitVec 64) :
    (p ↦ₛ List.replicate 48 0x5c#8) =
      (p ↦₆₄ 6655295901103053916#64) ∗
       ((p + 8#64) ↦₆₄ 6655295901103053916#64) ∗
       ((p + 16#64) ↦₆₄ 6655295901103053916#64) ∗
       ((p + 24#64) ↦₆₄ 6655295901103053916#64) ∗
       ((p + 32#64) ↦₆₄ 6655295901103053916#64) ∗
       ((p + 40#64) ↦₆₄ 6655295901103053916#64) := by
  rw [show List.replicate 48 0x5c#8 = unpack64 0x5c5c5c5c5c5c5c5c#64 ++ unpack64 0x5c5c5c5c5c5c5c5c#64 ++ unpack64 0x5c5c5c5c5c5c5c5c#64 ++ unpack64 0x5c5c5c5c5c5c5c5c#64 ++ unpack64 0x5c5c5c5c5c5c5c5c#64 ++ unpack64 0x5c5c5c5c5c5c5c5c#64 by rfl]
  simp only [pointsToBytes_append,unpack64_length,← pointsTo64_eq_pointsToBytes,
    List.length_append,Nat.reduceAdd,sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem outerCells (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    cellsO (s.sp + 432#64) 0 (arr (Spec.SHA256.blockWords (mask 92#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 0) =
      ((s.sp + 432#64) ↦₃₂ ((b0 ^^^ 92#8) ++ (b1 ^^^ 92#8) ++ (b2 ^^^ 92#8) ++ (b3 ^^^ 92#8))) ∗
       ((s.sp + 436#64) ↦₃₂ ((b4 ^^^ 92#8) ++ (b5 ^^^ 92#8) ++ (b6 ^^^ 92#8) ++ (b7 ^^^ 92#8))) ∗
       ((s.sp + 440#64) ↦₃₂ ((b8 ^^^ 92#8) ++ (b9 ^^^ 92#8) ++ (b10 ^^^ 92#8) ++ (b11 ^^^ 92#8))) ∗
       ((s.sp + 444#64) ↦₃₂ ((b12 ^^^ 92#8) ++ (b13 ^^^ 92#8) ++ (b14 ^^^ 92#8) ++ (b15 ^^^ 92#8))) ∗
       ((s.sp + 448#64) ↦ₛ List.replicate 48 0x5c#8) ∗
       ((s.sp + 496#64) ↦ₛ List.replicate 192 0#8) := by
  rw [show mask 92#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = [(b0 ^^^ 0x5c#8), (b1 ^^^ 0x5c#8), (b2 ^^^ 0x5c#8), (b3 ^^^ 0x5c#8), (b4 ^^^ 0x5c#8), (b5 ^^^ 0x5c#8), (b6 ^^^ 0x5c#8), (b7 ^^^ 0x5c#8), (b8 ^^^ 0x5c#8), (b9 ^^^ 0x5c#8), (b10 ^^^ 0x5c#8), (b11 ^^^ 0x5c#8), (b12 ^^^ 0x5c#8), (b13 ^^^ 0x5c#8), (b14 ^^^ 0x5c#8), (b15 ^^^ 0x5c#8), 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] by rfl,HMsg16.asWords, replace48]
  simp only [sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]
  rw [SeedCtx16.pair_r (a := s.sp + 432#64) (b := s.sp + 436#64) (by rw [BitVec.add_assoc];rfl),
    SeedCtx16.pair_r (a := s.sp + 440#64) (b := s.sp + 444#64) (by rw [BitVec.add_assoc];rfl)]
  rfl

set_option maxHeartbeats 22000000 in
theorem outer (s : State) (hms : MemsetOk) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215908#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (b2 ^^^ 0x5c#8))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (b9 ^^^ 0x5c#8))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.zeroExtend 64 (b10 ^^^ 0x5c#8))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (b11 ^^^ 0x5c#8))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (b12 ^^^ 0x5c#8))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.zeroExtend 64 (b13 ^^^ 0x5c#8))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 (b14 ^^^ 0x5c#8))
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (b15 ^^^ 0x5c#8))
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (next : ∀ (t : State) (r : Spec.SHA256.State), t.pc = 0x215ab4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      r = rounds (Spec.SHA256.schedule (mask 92#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) HMsg16.st0 64 →
      t.readReg64 (.gpr 22#5) = 0x200708#64 →
      t.readReg64 (.gpr 29#5) = BitVec.setWidth 64 r.1 →
      t.readReg64 (.gpr 28#5) = BitVec.setWidth 64 r.2.1 →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.2.1 →
      t.readReg64 (.gpr 26#5) = BitVec.setWidth 64 r.2.2.2.1 →
      t.readReg64 (.gpr 23#5) = BitVec.setWidth 64 r.2.2.2.2.1 →
      t.readReg64 (.gpr 27#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      t.readReg64 (.gpr 24#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.1 →
      t.readReg64 (.gpr 21#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.2 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       memRegion (s.sp + 432#64) 256 ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       memRegion (s.sp + 432#64) 256 ∗
       KTab ∗ F) post := by
  have hcode := prfMsg16_hasCode
  rw [memRegion_split' (b := (s.sp + 432#64)) (N := 256) (n := 4) (k := 252)
      (b' := (s.sp + 436#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 436#64)) (N := 252) (n := 4) (k := 248)
      (b' := (s.sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 440#64)) (N := 248) (n := 4) (k := 244)
      (b' := (s.sp + 444#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 444#64)) (N := 244) (n := 4) (k := 240)
      (b' := (s.sp + 448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 448#64)) (N := 240) (n := 48) (k := 192)
      (b' := (s.sp + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z444 => ?_
  refine SepWP.exists_elim fun z440 => ?_
  refine SepWP.exists_elim fun z436 => ?_
  refine SepWP.exists_elim fun z432 => ?_
  wp_sym_steps 6
  refine Mgf.pf (by sep_focus) (call_memset hms _ (s.sp + 496#64) 0#8 192 (by decide) _ 0x215920#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua xus cu _
  have us : u.sp = s.sp := by simp only [wp_norm,xus]
  refine Harness.Sha2.Sched.pre_eq ?_ (makeOuter u hms b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z432 z436 z440 z444 (KTab ∗ F) target post up ur ua
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [us];frame_perm
  · simp only [wp_norm, cu.2.2.2.2.2.2.2.2.1, x27]
  · simp only [wp_norm, cu.2.2.2.2.2.2.2.1, x26]
  · simp only [wp_norm, cu.2.2.2.2.2.2.1, x25]
  · simp only [wp_norm, cu.2.2.2.2.2.2.2.2.2.1, x28]
  · simp only [wp_norm, cu.2.2.2.2.2.1, x24]
  · simp only [wp_norm, cu.2.2.1, x21]
  · simp only [wp_norm, cu.2.2.2.2.2.2.2.2.2.2.1, x29]
  · simp only [wp_norm, cu.1, x19]
  · simp only [wp_norm, cu.2.2.2.1, x22]
  · simp only [wp_norm, cu.2.1,us]
  · simp only [wp_norm, cu.2.2.2.2.1,us]
  intro a ap ar aa sa a20 a19 a22 ca
  rw [us] at sa a20 ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (O.compute a (mask 92#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) (((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗ F) target post
    ap ar aa (by rw [sa]; exact a20) a19 a22 ?_)
  · rw [sa,outerCells];frame_perm
  intro t r tp tr ta ts hr rt t28 t27 t22 ct
  rw [sa] at ts ⊢
  obtain ⟨t29,_,t25,t26,t23,_,t24,t21⟩ := rt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t r tp tr ta ts hr t22 t29 t28 t25 t26 t23 t27 t24 t21
    (ct.trans (ca.trans (by simp only [wp_norm,cu.2.2.2.2.2.2.2.2.2.2.2]))))
  · frame_perm

end Harness.Sha2.PrfMsg16
