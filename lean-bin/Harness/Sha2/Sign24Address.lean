import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24BigEndian
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy24Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Sha2.Vfy24 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
set_option maxRecDepth 20000 in
set_option maxHeartbeats 25000000 in
theorem writeAddress (s : State) (X Y hp hd : Nat) (P : BitVec 64)
    (hx : X < 2^64) (hy : Y < 2^64) (hh : hp ≤ 9) (hd0 : 0 < hd) (hd64 : hd ≤ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21c01c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 hd)
    (x9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 X)
    (x11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 Y)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x22 : s.readReg64 (.gpr 22#5) = P)
    (next : ∀ t : State, t.pc = 0x21d8e4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21c070#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 496#64) →
      t.readReg64 (.gpr 1#5) = 0x1244672#64 →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (X % 2^hd) → KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (Y % 2^hp)) ∗
       ((s.sp + 48#64) ↦₆₄ P) ∗
       ((s.sp + 464#64) ↦₆₄ BitVec.ofNat 64 (X % 2^hd)) ∗
       ((s.sp + 472#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 480#64) ↦₃₂ BitVec.ofNat 32 (Y % 2^hp)) ∗
       ((s.sp + 484#64) ↦₃₂ 0#32) ∗
       ((s.sp + 488#64) ↦₃₂ 0#32) ∗
       Shake.Sign16.TypS ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 4 ∗
       memRegion (s.sp + 484#64) 4 ∗
       memRegion (s.sp + 488#64) 4 ∗
       Shake.Sign16.TypS ∗ F) post := by
  have hcode := sign24_hasCode
  unfold Shake.Sign16.TypS
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z488 => ?_
  refine SepWP.exists_elim fun z484 => ?_
  refine SepWP.exists_elim fun z480 => ?_
  refine SepWP.exists_elim fun z472 => ?_
  refine SepWP.exists_elim fun z464 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  wp_sym_steps 5
  rw [mask_eq hp (by omega),Shake.Ht16.leaf_and64 Y hp hy (by omega)]
  simp only [Shake.Ht16.leaf_hi_zero Y hp (by omega),not_true_eq_false,ite_false]
  wp_sym_steps 16
  simp only [neg_sh' hd hd0 hd64,lsl_lsr X hd hx hd0 hd64,mask_not hp (by omega)]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Shake.Sign16.TypS,wp_norm,BitVec.truncate_eq_setWidth,tr32]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals try (simp [wp_norm];done)
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem duplicateAddress (s : State) (T i hp k : Nat) (pad : BitVec 32)
     (hk : 2 ≤ k) (hk' : k ≤ 35)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21c070#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (next : ∀ t : State, t.pc = 0x21caf4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 464#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 472#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 480#64) ↦₆₄ (0#32 ++ BitVec.ofNat 32 i)) ∗
       ((s.sp + 488#64) ↦₆₄ (pad ++ 0#32)) ∗
       ((s.sp + 688#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 696#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 704#64) ↦₆₄ (0#32 ++ BitVec.ofNat 32 i)) ∗
       ((s.sp + 712#64) ↦₆₄ (pad ++ 0#32)) ∗
       ((s.sp + 4976#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4984#64) ↦₆₄ 4#64) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗
       ((s.sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 464#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 472#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 480#64) ↦₆₄ (0#32 ++ BitVec.ofNat 32 i)) ∗
       ((s.sp + 488#64) ↦₆₄ (pad ++ 0#32)) ∗
       memRegion (s.sp + 688#64) 8 ∗
       memRegion (s.sp + 696#64) 8 ∗
       memRegion (s.sp + 704#64) 8 ∗
       memRegion (s.sp + 712#64) 8 ∗
       memRegion (s.sp + 4976#64) 8 ∗
       memRegion (s.sp + 4984#64) 8 ∗
       memRegion (s.sp + 4992#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗ F) post := by
  have hcode := sign24_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z4992 => ?_
  refine SepWP.exists_elim fun z4984 => ?_
  refine SepWP.exists_elim fun z4976 => ?_
  refine SepWP.exists_elim fun z712 => ?_
  refine SepWP.exists_elim fun z704 => ?_
  refine SepWP.exists_elim fun z696 => ?_
  refine SepWP.exists_elim fun z688 => ?_
  wp_sym_steps 12
  have nz : (BitVec.setWidth 32 (BitVec.ofNat 64 k) == 0#32) = false := by
    simp only [beq_eq_false_iff_ne];bv_omega
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm];try frame_perm
  · simp [wp_norm,nz] <;> bv_omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign24
