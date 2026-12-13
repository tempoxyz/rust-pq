import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16OuterBlock
import Harness.Sha2.PrfMsg16Inner
import Harness.Sha2.PrfMsg16Write
import Harness.Sha2.PrfMsg16PadDigest
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
theorem finish (s : State) (hms : MemsetOk) (out : BitVec 64) (din : List (BitVec 8))
    (v : Spec.SHA256.State) (hd : din.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215ab4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 v.1)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 v.2.1)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.2.1)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 v.2.2.2.1)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 v.2.2.2.2.1)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 v.2.2.2.2.2.1)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.1)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.2)
    (next : ∀ t : State, t.pc = 0x215ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 144#64) ↦ₛ din) ∗
       memRegion (s.sp + 688#64) 256 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (out ↦ₛ (((SF256.digest (Spec.SHA256.compress [(v.1 + 0x6a09e667#32), (v.2.1 + 0xbb67ae85#32), (v.2.2.1 + 0x3c6ef372#32), (v.2.2.2.1 + 0xa54ff53a#32), (v.2.2.2.2.1 + 0x510e527f#32), (v.2.2.2.2.2.1 + 0x9b05688c#32), (v.2.2.2.2.2.2.1 + 0x1f83d9ab#32), (v.2.2.2.2.2.2.2 + 0x5be0cd19#32)] (lastBlock din)))).take 16)) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 144#64) ↦ₛ din) ∗
       memRegion (s.sp + 688#64) 256 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       memRegion out 16 ∗
       KTab ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (padDigest s hms din hd (((s.sp + 56#64) ↦₆₄ out) ∗
       memRegion out 16 ∗
       KTab ∗ F)
    target post hpc hrun hal ?_)
  · frame_perm
  intro u up ur ua us u20 u8 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (emit u out din v F target post up ur ua (by rw [us];exact u20) u8
    ((ku.1 22#5 (by decide)).trans x22) ((ku.1 29#5 (by decide)).trans x29) ((ku.1 28#5 (by decide)).trans x28) ((ku.1 25#5 (by decide)).trans x25) ((ku.1 26#5 (by decide)).trans x26) ((ku.1 23#5 (by decide)).trans x23) ((ku.1 27#5 (by decide)).trans x27) ((ku.1 24#5 (by decide)).trans x24) ((ku.1 21#5 (by decide)).trans x21) ?_)
  · rw [us];try frame_perm
  intro t tp tr ta ts ct
  rw [us] at ts ⊢
  exact next t tp tr ta ts (ct.trans ku.2.2)

set_option maxHeartbeats 27000000 in
set_option maxRecDepth 7000 in
theorem raw (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (input : List (BitVec 8)) (p out : BitVec 64) (len off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (hl : input.length = 16+len)
    (hf : off+2048 ≤ 0x1000000) (hm : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2155a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x20 : s.readReg64 (.gpr 20#5) = 16#64)
    (next : ∀ t : State, t.pc = 0x215ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 56 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 112#64) 832 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt s.sp 720 ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       (out ↦ₛ ((SF256.digest (Spec.SHA256.compress (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x5c#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) (lastBlock (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 64 input)))).take 16)) ∗
       HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 56 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 112#64) 832 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt s.sp 720 ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       memRegion out 16 ∗
       HeapAt off ∗ F) post := by
  rw [memRegion_split' (b := s.sp) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 24) (n := 16) (k := 8)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 832) (n := 32) (k := 800)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 800) (n := 32) (k := 768)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 768) (n := 256) (k := 512)
      (b' := (s.sp + 432#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 432#64)) (N := 512) (n := 256) (k := 256)
      (b' := (s.sp + 688#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)] at next ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (inner s hms hmc p len off b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 input hl hf hm
    (memRegion (s.sp + 432#64) 256 ∗
       memRegion (s.sp + 688#64) 256 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       memRegion out 16 ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 80#64) 8 ∗ F) target post hpc hrun hal x20 x21 ?_)
  · frame_perm
  intro u up ur ua us u27 u26 u25 u28 u24 u21 u29 u19 u22 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (outer u hms b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       memRegion (s.sp + 176#64) 256 ∗
       ((s.sp + 112#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]))) ∗
       ((s.sp + 144#64) ↦ₛ (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 64 input)) ∗
       (p ↦ₛ input) ∗
       stackFrameAt s.sp 720 ∗
       HeapPost off ∗
       memRegion (s.sp + 688#64) 256 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       memRegion out 16 ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 80#64) 8 ∗ F) target post up ur ua u27 u26 u25 u28 u24 u21 u29 u19 u22 ?_)
  · rw [us];frame_perm
  intro v0 v vp vr va vs hv v22 v29 v28 v25 v26 v23 v27 v24 v21 cv
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (finish v0 hms out (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 64 input) v (inner_len _ _)
    (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       memRegion (s.sp + 176#64) 256 ∗
       ((s.sp + 112#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]))) ∗
       (p ↦ₛ input) ∗
       stackFrameAt s.sp 720 ∗
       HeapPost off ∗
       memRegion (s.sp + 432#64) 256 ∗
       ((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 80#64) 8 ∗ F) target post vp vr va v22 v29 v28 v25 v26 v23 v27 v24 v21 ?_)
  · rw [vs];frame_perm
  intro t tp tr ta ts ct
  rw [vs] at ts ⊢
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts (ct.trans (cv.trans cu)))
  have bias : (Spec.SHA256.compress Spec.SHA256.H0 (mask 92#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) = [(v.1 + 0x6a09e667#32), (v.2.1 + 0xbb67ae85#32), (v.2.2.1 + 0x3c6ef372#32), (v.2.2.2.1 + 0xa54ff53a#32), (v.2.2.2.2.1 + 0x510e527f#32), (v.2.2.2.2.2.1 + 0x9b05688c#32), (v.2.2.2.2.2.2.1 + 0x1f83d9ab#32), (v.2.2.2.2.2.2.2 + 0x5be0cd19#32)] := by
    rw [show Spec.SHA256.H0 = [0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32] by rfl,SF256.compress_eq _ _ _ _ _ _ _ _ _ v hv.symm]
  rw [bias,memRegion_split' (b := (s.sp + 8#64)) (N := 48) (n := 4) (k := 44)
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
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 8#64) (BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 12#64) (BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 16#64) (BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 20#64) (BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 24#64) (BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 28#64) (BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 32#64) (BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 36#64) (BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 40#64) (BitVec.zeroExtend 32 b14)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 44#64) (BitVec.zeroExtend 32 b15)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 48#64) (BitVec.ofNat 64 len)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 64#64) ((b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 72#64) ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8))) ?_
  refine Mgf.ent1 (A := ((s.sp + 112#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])))) (by sep_focus) (pointsToBytes_entails_memRegion_of_length (by rw [enc32_length, SF256.compress_length])) ?_
  refine Mgf.ent1 (A := ((s.sp + 144#64) ↦ₛ (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 64 input))) (by sep_focus) (pointsToBytes_entails_memRegion_of_length (inner_len _ _)) ?_
  exact Entails.of_eq (by frame_perm)

theorem engine (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (key input : List (BitVec 8))
    (p : BitVec 64) (len off : Nat) (hk : key.length = 16) (hl : input.length = 16+len)
    (hf : off+2048 ≤ 0x1000000) (hm : len < 2^32)
    (out : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2155a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x20 : s.readReg64 (.gpr 20#5) = 16#64)
    (next : ∀ t : State, t.pc = 0x215ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 56 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 112#64) 832 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ key) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt s.sp 720 ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       (out ↦ₛ ((SF256.digest (Spec.SHA256.compress (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x5c#8 key)) (lastBlock (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 key)) 64 input)))).take 16)) ∗
       SF256.HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 56 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 112#64) 832 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ key) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt s.sp 720 ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       memRegion out 16 ∗
       HeapAt off ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8, key = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :=
    match key, hk with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩
  refine Harness.Sha2.Sched.pre_eq ?_ (raw s hms hmc input p out len off b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 hl hf hm F target post
    hpc hrun hal x21 x20 ?_)
  · frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ct)
  · frame_perm

end Harness.Sha2.PrfMsg16
