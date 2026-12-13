import Harness.Sha2.PrfMsg24Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg24Pads
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem span64 (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (w64 w72 w80 : BitVec 64)
    (h64 : unpack64 w64 = [(b0 ^^^ 0x36#8), (b1 ^^^ 0x36#8), (b2 ^^^ 0x36#8), (b3 ^^^ 0x36#8), (b4 ^^^ 0x36#8), (b5 ^^^ 0x36#8), (b6 ^^^ 0x36#8), (b7 ^^^ 0x36#8)])
    (h72 : unpack64 w72 = [(b8 ^^^ 0x36#8), (b9 ^^^ 0x36#8), (b10 ^^^ 0x36#8), (b11 ^^^ 0x36#8), (b12 ^^^ 0x36#8), (b13 ^^^ 0x36#8), (b14 ^^^ 0x36#8), (b15 ^^^ 0x36#8)])
    (h80 : unpack64 w80 = [(b16 ^^^ 0x36#8), (b17 ^^^ 0x36#8), (b18 ^^^ 0x36#8), (b19 ^^^ 0x36#8), (b20 ^^^ 0x36#8), (b21 ^^^ 0x36#8), (b22 ^^^ 0x36#8), (b23 ^^^ 0x36#8)]) :
    ((s.sp + 64#64) ↦ₛ (mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23])) =
      ((s.sp + 64#64) ↦₆₄ w64) ∗
       ((s.sp + 72#64) ↦₆₄ w72) ∗
       ((s.sp + 80#64) ↦₆₄ w80) ∗ ((s.sp + 88#64) ↦ₛ List.replicate 104 0x36#8) := by
  rw [show mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] =
      unpack64 w64 ++ unpack64 w72 ++ unpack64 w80 ++ List.replicate 104 0x36#8 by rw [h64, h72, h80];rfl]
  simp only [pointsToBytes_append,unpack64_length,List.length_append,
    Nat.reduceAdd,← pointsTo64_eq_pointsToBytes,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem span192 (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (w192 w200 w208 : BitVec 64)
    (h192 : unpack64 w192 = [(b0 ^^^ 0x5c#8), (b1 ^^^ 0x5c#8), (b2 ^^^ 0x5c#8), (b3 ^^^ 0x5c#8), (b4 ^^^ 0x5c#8), (b5 ^^^ 0x5c#8), (b6 ^^^ 0x5c#8), (b7 ^^^ 0x5c#8)])
    (h200 : unpack64 w200 = [(b8 ^^^ 0x5c#8), (b9 ^^^ 0x5c#8), (b10 ^^^ 0x5c#8), (b11 ^^^ 0x5c#8), (b12 ^^^ 0x5c#8), (b13 ^^^ 0x5c#8), (b14 ^^^ 0x5c#8), (b15 ^^^ 0x5c#8)])
    (h208 : unpack64 w208 = [(b16 ^^^ 0x5c#8), (b17 ^^^ 0x5c#8), (b18 ^^^ 0x5c#8), (b19 ^^^ 0x5c#8), (b20 ^^^ 0x5c#8), (b21 ^^^ 0x5c#8), (b22 ^^^ 0x5c#8), (b23 ^^^ 0x5c#8)]) :
    ((s.sp + 192#64) ↦ₛ (mask 0x5c#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23])) =
      ((s.sp + 192#64) ↦₆₄ w192) ∗
       ((s.sp + 200#64) ↦₆₄ w200) ∗
       ((s.sp + 208#64) ↦₆₄ w208) ∗ ((s.sp + 216#64) ↦ₛ List.replicate 104 0x5c#8) := by
  rw [show mask 0x5c#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] =
      unpack64 w192 ++ unpack64 w200 ++ unpack64 w208 ++ List.replicate 104 0x5c#8 by rw [h192, h200, h208];rfl]
  simp only [pointsToBytes_append,unpack64_length,List.length_append,
    Nat.reduceAdd,← pointsTo64_eq_pointsToBytes,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 20000 in
theorem pad (s : State) (key : List (BitVec 8)) (hk : key.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d2d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21d39c#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 320#64) →
      t.readReg64 (.gpr 1#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 2#5) = (s.sp + 64#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 23#5) = 128#64 →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      ((0x124465a#64 ↦ₛ key) ∗
       memRegion s.sp 16 ∗
       ((s.sp + 64#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 192#64) ↦ₛ (mask 0x5c#8 key)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x124465a#64 ↦ₛ key) ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 192#64) 24 ∗
       ((s.sp + 88#64) ↦ₛ List.replicate 104 0x36#8) ∗
       ((s.sp + 216#64) ↦ₛ List.replicate 104 0x5c#8) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8, key = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] :=
    match key, hk with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩
  rw [memRegion_split' (b := s.sp) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (loadPad s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 z0 z8 z64 z72 z80 z192 z200 z208
    (((s.sp + 88#64) ↦ₛ List.replicate 104 0x36#8) ∗
       ((s.sp + 216#64) ↦ₛ List.replicate 104 0x5c#8) ∗ F) target post hpc hrun hal ?_)
  · simp only [sepConj_assoc]
  intro t tp tr ta ts tl t0 t1 t2 t3 t4 t22 t23 kt w0 w8 w64 w72 w80 w192 w200 w208 h64 h72 h80 h192 h200 h208
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts tl t0 t1 t2 t3 t4 t22 t23 kt)
  rw [span64 s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 w64 w72 w80 h64 h72 h80,span192 s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 w192 w200 w208 h192 h200 h208,memRegion_split' (b := s.sp) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 8#64)) rfl rfl (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion s.sp w0) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 8#64) w8) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg24
