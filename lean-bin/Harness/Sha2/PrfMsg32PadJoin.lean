import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Pads
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem span96 (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) (w96 w104 w112 w120 w128 w136 w144 w152 w160 w168 w176 w184 w192 w200 w208 w216 : BitVec 64)
    (h96 : unpack64 w96 = [(b0 ^^^ 0x36#8), (b1 ^^^ 0x36#8), (b2 ^^^ 0x36#8), (b3 ^^^ 0x36#8), (b4 ^^^ 0x36#8), (b5 ^^^ 0x36#8), (b6 ^^^ 0x36#8), (b7 ^^^ 0x36#8)])
    (h104 : unpack64 w104 = [(b8 ^^^ 0x36#8), (b9 ^^^ 0x36#8), (b10 ^^^ 0x36#8), (b11 ^^^ 0x36#8), (b12 ^^^ 0x36#8), (b13 ^^^ 0x36#8), (b14 ^^^ 0x36#8), (b15 ^^^ 0x36#8)])
    (h112 : unpack64 w112 = [(b16 ^^^ 0x36#8), (b17 ^^^ 0x36#8), (b18 ^^^ 0x36#8), (b19 ^^^ 0x36#8), (b20 ^^^ 0x36#8), (b21 ^^^ 0x36#8), (b22 ^^^ 0x36#8), (b23 ^^^ 0x36#8)])
    (h120 : unpack64 w120 = [(b24 ^^^ 0x36#8), (b25 ^^^ 0x36#8), (b26 ^^^ 0x36#8), (b27 ^^^ 0x36#8), (b28 ^^^ 0x36#8), (b29 ^^^ 0x36#8), (b30 ^^^ 0x36#8), (b31 ^^^ 0x36#8)])
    (h128 : unpack64 w128 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h136 : unpack64 w136 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h144 : unpack64 w144 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h152 : unpack64 w152 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h160 : unpack64 w160 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h168 : unpack64 w168 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h176 : unpack64 w176 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h184 : unpack64 w184 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h192 : unpack64 w192 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h200 : unpack64 w200 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h208 : unpack64 w208 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8])
    (h216 : unpack64 w216 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8]) :
    ((s.sp + 96#64) ↦ₛ (mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])) =
      ((s.sp + 96#64) ↦₆₄ w96) ∗
       ((s.sp + 104#64) ↦₆₄ w104) ∗
       ((s.sp + 112#64) ↦₆₄ w112) ∗
       ((s.sp + 120#64) ↦₆₄ w120) ∗
       ((s.sp + 128#64) ↦₆₄ w128) ∗
       ((s.sp + 136#64) ↦₆₄ w136) ∗
       ((s.sp + 144#64) ↦₆₄ w144) ∗
       ((s.sp + 152#64) ↦₆₄ w152) ∗
       ((s.sp + 160#64) ↦₆₄ w160) ∗
       ((s.sp + 168#64) ↦₆₄ w168) ∗
       ((s.sp + 176#64) ↦₆₄ w176) ∗
       ((s.sp + 184#64) ↦₆₄ w184) ∗
       ((s.sp + 192#64) ↦₆₄ w192) ∗
       ((s.sp + 200#64) ↦₆₄ w200) ∗
       ((s.sp + 208#64) ↦₆₄ w208) ∗
       ((s.sp + 216#64) ↦₆₄ w216) := by
  rw [show mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
      unpack64 w96 ++ unpack64 w104 ++ unpack64 w112 ++ unpack64 w120 ++ unpack64 w128 ++ unpack64 w136 ++ unpack64 w144 ++ unpack64 w152 ++ unpack64 w160 ++ unpack64 w168 ++ unpack64 w176 ++ unpack64 w184 ++ unpack64 w192 ++ unpack64 w200 ++ unpack64 w208 ++ unpack64 w216 by rw [h96, h104, h112, h120, h128, h136, h144, h152, h160, h168, h176, h184, h192, h200, h208, h216];rfl]
  simp only [pointsToBytes_append,unpack64_length,List.length_append,
    Nat.reduceAdd,← pointsTo64_eq_pointsToBytes,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem span224 (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) (w224 w232 w240 w248 w256 w264 w272 w280 w288 w296 w304 w312 w320 w328 w336 w344 : BitVec 64)
    (h224 : unpack64 w224 = [(b0 ^^^ 0x5c#8), (b1 ^^^ 0x5c#8), (b2 ^^^ 0x5c#8), (b3 ^^^ 0x5c#8), (b4 ^^^ 0x5c#8), (b5 ^^^ 0x5c#8), (b6 ^^^ 0x5c#8), (b7 ^^^ 0x5c#8)])
    (h232 : unpack64 w232 = [(b8 ^^^ 0x5c#8), (b9 ^^^ 0x5c#8), (b10 ^^^ 0x5c#8), (b11 ^^^ 0x5c#8), (b12 ^^^ 0x5c#8), (b13 ^^^ 0x5c#8), (b14 ^^^ 0x5c#8), (b15 ^^^ 0x5c#8)])
    (h240 : unpack64 w240 = [(b16 ^^^ 0x5c#8), (b17 ^^^ 0x5c#8), (b18 ^^^ 0x5c#8), (b19 ^^^ 0x5c#8), (b20 ^^^ 0x5c#8), (b21 ^^^ 0x5c#8), (b22 ^^^ 0x5c#8), (b23 ^^^ 0x5c#8)])
    (h248 : unpack64 w248 = [(b24 ^^^ 0x5c#8), (b25 ^^^ 0x5c#8), (b26 ^^^ 0x5c#8), (b27 ^^^ 0x5c#8), (b28 ^^^ 0x5c#8), (b29 ^^^ 0x5c#8), (b30 ^^^ 0x5c#8), (b31 ^^^ 0x5c#8)])
    (h256 : unpack64 w256 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h264 : unpack64 w264 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h272 : unpack64 w272 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h280 : unpack64 w280 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h288 : unpack64 w288 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h296 : unpack64 w296 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h304 : unpack64 w304 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h312 : unpack64 w312 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h320 : unpack64 w320 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h328 : unpack64 w328 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h336 : unpack64 w336 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8])
    (h344 : unpack64 w344 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8]) :
    ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])) =
      ((s.sp + 224#64) ↦₆₄ w224) ∗
       ((s.sp + 232#64) ↦₆₄ w232) ∗
       ((s.sp + 240#64) ↦₆₄ w240) ∗
       ((s.sp + 248#64) ↦₆₄ w248) ∗
       ((s.sp + 256#64) ↦₆₄ w256) ∗
       ((s.sp + 264#64) ↦₆₄ w264) ∗
       ((s.sp + 272#64) ↦₆₄ w272) ∗
       ((s.sp + 280#64) ↦₆₄ w280) ∗
       ((s.sp + 288#64) ↦₆₄ w288) ∗
       ((s.sp + 296#64) ↦₆₄ w296) ∗
       ((s.sp + 304#64) ↦₆₄ w304) ∗
       ((s.sp + 312#64) ↦₆₄ w312) ∗
       ((s.sp + 320#64) ↦₆₄ w320) ∗
       ((s.sp + 328#64) ↦₆₄ w328) ∗
       ((s.sp + 336#64) ↦₆₄ w336) ∗
       ((s.sp + 344#64) ↦₆₄ w344) := by
  rw [show mask 0x5c#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
      unpack64 w224 ++ unpack64 w232 ++ unpack64 w240 ++ unpack64 w248 ++ unpack64 w256 ++ unpack64 w264 ++ unpack64 w272 ++ unpack64 w280 ++ unpack64 w288 ++ unpack64 w296 ++ unpack64 w304 ++ unpack64 w312 ++ unpack64 w320 ++ unpack64 w328 ++ unpack64 w336 ++ unpack64 w344 by rw [h224, h232, h240, h248, h256, h264, h272, h280, h288, h296, h304, h312, h320, h328, h336, h344];rfl]
  simp only [pointsToBytes_append,unpack64_length,List.length_append,
    Nat.reduceAdd,← pointsTo64_eq_pointsToBytes,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 20000 in
theorem pad (s : State) (key : List (BitVec 8)) (hk : key.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223eec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x223fdc#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 352#64) →
      t.readReg64 (.gpr 1#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 2#5) = (s.sp + 96#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 23#5) = 128#64 →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      ((0x1244662#64 ↦ₛ key) ∗
       memRegion s.sp 32 ∗
       ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244662#64 ↦ₛ key) ∗
       memRegion s.sp 32 ∗
       memRegion (s.sp + 96#64) 128 ∗
       memRegion (s.sp + 224#64) 128 ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8, key = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] :=
    match key, hk with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  rw [memRegion_split' (b := s.sp) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 8#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 120) (n := 8) (k := 112)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 112) (n := 8) (k := 104)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 120) (n := 8) (k := 112)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 240#64)) (N := 112) (n := 8) (k := 104)
      (b' := (s.sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 248#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 256#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 264#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 272#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 280#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 288#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 296#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 304#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 312#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 320#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 328#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 336#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z344 => ?_
  refine SepWP.exists_elim fun z336 => ?_
  refine SepWP.exists_elim fun z328 => ?_
  refine SepWP.exists_elim fun z320 => ?_
  refine SepWP.exists_elim fun z312 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  refine SepWP.exists_elim fun z296 => ?_
  refine SepWP.exists_elim fun z288 => ?_
  refine SepWP.exists_elim fun z280 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine SepWP.exists_elim fun z264 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (loadPad s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 z0 z8 z16 z24 z96 z104 z112 z120 z128 z136 z144 z152 z160 z168 z176 z184 z192 z200 z208 z216 z224 z232 z240 z248 z256 z264 z272 z280 z288 z296 z304 z312 z320 z328 z336 z344
    F target post hpc hrun hal ?_)
  · simp only [sepConj_assoc]
  intro t tp tr ta ts tl t0 t1 t2 t3 t4 t22 t23 kt w0 w8 w16 w24 w96 w104 w112 w120 w128 w136 w144 w152 w160 w168 w176 w184 w192 w200 w208 w216 w224 w232 w240 w248 w256 w264 w272 w280 w288 w296 w304 w312 w320 w328 w336 w344 h96 h104 h112 h120 h128 h136 h144 h152 h160 h168 h176 h184 h192 h200 h208 h216 h224 h232 h240 h248 h256 h264 h272 h280 h288 h296 h304 h312 h320 h328 h336 h344
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts tl t0 t1 t2 t3 t4 t22 t23 kt)
  rw [span96 s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 w96 w104 w112 w120 w128 w136 w144 w152 w160 w168 w176 w184 w192 w200 w208 w216 h96 h104 h112 h120 h128 h136 h144 h152 h160 h168 h176 h184 h192 h200 h208 h216,span224 s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 w224 w232 w240 w248 w256 w264 w272 w280 w288 w296 w304 w312 w320 w328 w336 w344 h224 h232 h240 h248 h256 h264 h272 h280 h288 h296 h304 h312 h320 h328 h336 h344,memRegion_split' (b := s.sp) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 8#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion s.sp w0) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 8#64) w8) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 16#64) w16) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 24#64) w24) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg32
