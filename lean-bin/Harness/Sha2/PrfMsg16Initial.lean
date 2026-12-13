import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Assemble
import Harness.Sha2.PrfMsg16Feed
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 28000000 in
theorem initial (s : State) (p : BitVec 64) (len : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2155bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = (s.sp + 240#64))
    (x20 : s.readReg64 (.gpr 20#5) = 16#64)
    (next : ∀ t : State, t.pc = 0x21a194#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x215908#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 112#64) →
      t.readReg64 (.gpr 2#5) = 64#64 →
      t.readReg64 (.gpr 3#5) = p →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16+len) →
      t.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (b2 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (b9 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 25#5) = BitVec.zeroExtend 64 (b10 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (b11 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (b12 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 21#5) = BitVec.zeroExtend 64 (b13 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 (b14 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (b15 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 22#5) = 0x200708#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       ((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       ((s.sp + 112#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]))) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       memRegion (s.sp + 176#64) 256 ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ShiftTables ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 44#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 8#64) 4 ∗
       memRegion (s.sp + 12#64) 4 ∗
       memRegion (s.sp + 16#64) 4 ∗
       memRegion (s.sp + 20#64) 4 ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 28#64) 4 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 116#64) 4 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 192 0#8) ∗
       KTab ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (assemble s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 (((s.sp + 96#64) ↦₆₄ p) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       memRegion (s.sp + 8#64) 4 ∗
       memRegion (s.sp + 12#64) 4 ∗
       memRegion (s.sp + 16#64) 4 ∗
       memRegion (s.sp + 20#64) 4 ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 28#64) 4 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 116#64) 4 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       KTab ∗ F)
    target post hpc hrun hal x22 x20 ?_)
  · frame_perm
  intro u up ur ua us u0 u1 u2 u3 u4 u10 u11 u12 u13 u14 u15 u16 u17 u18 u5 u22 u20 cu
  rw [← us] at u22
  refine Harness.Sha2.Sched.pre_eq ?_ (I.compute u (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])
    (((s.sp + 96#64) ↦₆₄ p) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       memRegion (s.sp + 8#64) 4 ∗
       memRegion (s.sp + 12#64) 4 ∗
       memRegion (s.sp + 16#64) 4 ∗
       memRegion (s.sp + 20#64) 4 ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 28#64) 4 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 116#64) 4 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       ((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗ F) target post up ur ua u22 u5 ?_)
  · rw [us];frame_perm
  intro a r ap ar aa sa hr rr a26 a7 a22 ka
  rw [us] at sa ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (feed a p len b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 r
    ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       memRegion (s.sp + 176#64) 256 ∗
       KTab ∗ F) target post ap ar aa
    ((ka.1 0#5 (by decide)).trans u0) ((ka.1 1#5 (by decide)).trans u1) ((ka.1 2#5 (by decide)).trans u2) ((ka.1 3#5 (by decide)).trans u3) ((ka.1 4#5 (by decide)).trans u4) ((ka.1 10#5 (by decide)).trans u10) ((ka.1 11#5 (by decide)).trans u11) ((ka.1 12#5 (by decide)).trans u12) ((ka.1 13#5 (by decide)).trans u13) ((ka.1 14#5 (by decide)).trans u14) ((ka.1 15#5 (by decide)).trans u15) ((ka.1 16#5 (by decide)).trans u16) ((ka.1 17#5 (by decide)).trans u17) ((ka.1 18#5 (by decide)).trans u18) ((ka.1 20#5 (by decide)).trans u20) a26 a7 a22 rr ?_)
  · rw [sa];frame_perm
  intro t tp tr ta ts lr t0 t1 t2 t3 t4 t27 t26 t25 t28 t24 t21 t29 t19 t22 ct
  rw [sa] at t0 t1 ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts lr t0 t1 t2 t3 t4 t27 t26 t25 t28 t24 t21 t29 t19 t22
    (ct.trans (ka.2.2.trans cu)))
  rw [show (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) = [(r.1 + 0x6a09e667#32), (r.2.1 + 0xbb67ae85#32), (r.2.2.1 + 0x3c6ef372#32), (r.2.2.2.1 + 0xa54ff53a#32), (r.2.2.2.2.1 + 0x510e527f#32), (r.2.2.2.2.2.1 + 0x9b05688c#32), (r.2.2.2.2.2.2.1 + 0x1f83d9ab#32), (r.2.2.2.2.2.2.2 + 0x5be0cd19#32)] by
    rw [show Spec.SHA256.H0 = [0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32] by rfl,
      SF256.compress_eq _ _ _ _ _ _ _ _ _ r hr.symm],enc32_cells8]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  try frame_perm

set_option maxHeartbeats 20000000 in
theorem beginInner (s : State) (hms : MemsetOk) (p : BitVec 64) (len : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2155a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = 16#64)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x21a194#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x215908#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 112#64) →
      t.readReg64 (.gpr 2#5) = 64#64 →
      t.readReg64 (.gpr 3#5) = p →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16+len) →
      t.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (b2 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (b9 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 25#5) = BitVec.zeroExtend 64 (b10 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (b11 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (b12 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 21#5) = BitVec.zeroExtend 64 (b13 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 (b14 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (b15 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 22#5) = 0x200708#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       ((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       ((s.sp + 112#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]))) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       memRegion (s.sp + 176#64) 256 ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 8#64) 48 ∗
       memRegion (s.sp + 64#64) 16 ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       memRegion (s.sp + 112#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ShiftTables ∗
       KTab ∗ F) post := by
  have hcode := prfMsg16_hasCode
  rw [memRegion_split' (b := (s.sp + 8#64)) (N := 48) (n := 4) (k := 44)
      (b' := (s.sp + 12#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 12#64)) (N := 44) (n := 4) (k := 40)
      (b' := (s.sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 40) (n := 4) (k := 36)
      (b' := (s.sp + 20#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 20#64)) (N := 36) (n := 4) (k := 32)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 32) (n := 4) (k := 28)
      (b' := (s.sp + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 28#64)) (N := 28) (n := 4) (k := 24)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 24) (n := 4) (k := 20)
      (b' := (s.sp + 36#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 36#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 44#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 32) (n := 4) (k := 28)
      (b' := (s.sp + 116#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 116#64)) (N := 28) (n := 4) (k := 24)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 24) (n := 4) (k := 20)
      (b' := (s.sp + 124#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 124#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 132#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 256) (n := 8) (k := 248)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 248) (n := 8) (k := 240)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 240) (n := 8) (k := 232)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 232) (n := 8) (k := 224)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 224) (n := 8) (k := 216)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 216#64)) (N := 216) (n := 8) (k := 208)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 208) (n := 8) (k := 200)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 200) (n := 8) (k := 192)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight (s.sp + 48#64),sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z => ?_
  wp_sym_steps 7
  refine Mgf.pf (by sep_focus) (call_memset hms _ (s.sp + 240#64) 0#8 192 (by decide) _ 0x2155bc#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro a ap ar aa xas ca _
  have asp : a.sp = s.sp := by simp only [wp_norm,xas]
  refine Harness.Sha2.Sched.pre_eq ?_ (initial a p len b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 F target post ap ar aa ?_ ?_ ?_)
  · simp only [asp];frame_perm
  · simp only [wp_norm,ca.2.2.2.1,asp]
  · simp only [wp_norm,ca.2.1,x20]
  intro t tp tr ta ts lr t0 t1 t2 t3 t4 t27 t26 t25 t28 t24 t21 t29 t19 t22 ct
  rw [asp] at t0 t1 ts ⊢
  exact next t tp tr ta ts lr t0 t1 t2 t3 t4 t27 t26 t25 t28 t24 t21 t29 t19 t22 (ct.trans (by simp only [wp_norm,ca.2.2.2.2.2.2.2.2.2.2.2]))

end Harness.Sha2.PrfMsg16
