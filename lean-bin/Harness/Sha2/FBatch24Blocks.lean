/- Consecutive calls to the linked memset for the 64-byte rows. -/
import Harness.Sha2.FBatch24Code
import Harness.MemOps
import Harness.Keep
import KeccakBin.Round
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.FBatch24.Blocks

arm64_proof_prelude

/-- The callee-saved general registers. -/
abbrev KR : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- The buffer at buf with its first k blocks zeroed. -/
abbrev Z (buf : BitVec 64) (k : Nat) : SepProp :=
  (buf ↦ₛ List.replicate (64 * k) 0#8) ∗
    memRegion (buf + BitVec.ofNat 64 (64 * k)) (8192 - 64 * k)

/-- memset of block k. -/
theorem ms_gen (hms : MemsetOk) (s : State) (buf : BitVec 64) (k : Nat) (hk : k < 128)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * k))
    (hx1 : (s.readReg32 .x1).truncate 8 = 0#8) (hx2 : s.readReg64 .x2 = 64#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf (Z buf (k + 1) ∗ F) post) :
    SepWP Harness.Text.textProg target s (Z buf k ∗ F) post := by
  simp only [Z]
  rw [memRegion_split' (n := 64) (k := 8192 - 64 * (k + 1))
    (b' := buf + BitVec.ofNat 64 (64 * (k + 1))) (by omega)
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]) (by omega)]
  refine KeccakBin.Round.sepWP_of_pre_eq (P' := memRegion (buf + BitVec.ofNat 64 (64 * k)) 64 ∗
    ((buf ↦ₛ List.replicate (64 * k) 0#8) ∗
      memRegion (buf + BitVec.ofNat 64 (64 * (k + 1))) (8192 - 64 * (k + 1)) ∗ F)) (by ac_rfl) ?_
  refine call_memset hms s _ 0#8 64 (by decide) _ ret target post hpc hrun hal hlr hx0 hx1 hx2 ?_
  intro sf h1 h2 h3 h4 h5 _
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext sf h1 h2 h3 h4 h5)
  simp only [Z]
  rw [show 64 * (k + 1) = 64 * k + 64 by omega, List.replicate_add, pointsToBytes_append,
    List.length_replicate]
  ac_rfl

/-- Effect of one or more consecutive unrolled memset calls. -/
def ZerosTo (k l : Nat) (pc ret : BitVec 64) : Prop :=
  ∀ (_hms : MemsetOk) (s : State) (buf : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = buf →
    (∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → KeepRegs KR s t →
      SepWP Harness.Text.textProg target t (Z buf l ∗ F) post) →
    SepWP Harness.Text.textProg target s (Z buf k ∗ F) post

theorem ZerosTo.trans {k l j : Nat} {p q r : BitVec 64} (a : ZerosTo k l p q)
    (b : ZerosTo l j q r) : ZerosTo k j p r := by
  intro hms s buf F tg post pc run al reg next
  refine a hms s buf F tg post pc run al reg ?_
  intro u pu ru au su ku
  refine b hms u buf F tg post pu ru au ((ku.1 19#5 (by decide)).trans reg) ?_
  intro t pt rt at' st kt
  exact next t pt rt at' (st.trans su) (ku.trans kt)

set_option hygiene false in
macro "batch_24Blocks_keep" : tactic => `(tactic| (
  have hk := Harness.KeepRegs.of_calleeSaved (rs := KR) (by decide) hcs
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [hk.1 r hr]
    simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · rw [hk.2.1]; simp [wp_norm]
  · rw [hk.2.2]; simp [wp_norm]))

set_option hygiene false in
macro "zero_24Blocks " k:num " steps " count:num " returns " pc:term : tactic => `(tactic| (
  intro hms s buf F target post hpc hrun hal hx19 hnext
  have hcode := fBatch24_hasCode
  wp_sym_steps $count
  refine ms_gen hms _ buf $k (by decide) F $pc target post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  intro sf h1 h2 h3 h4 hcs
  refine hnext sf h1 h2 h3 (by rw [h4]; try simp [wp_norm]) ?_
  batch_24Blocks_keep))

theorem ms2 : ZerosTo 2 3 0x221d9c#64 0x221dac#64 := by zero_24Blocks 2 steps 4 returns 0x221dac#64
theorem ms3 : ZerosTo 3 4 0x221dac#64 0x221dbc#64 := by zero_24Blocks 3 steps 4 returns 0x221dbc#64
theorem ms4 : ZerosTo 4 5 0x221dbc#64 0x221dcc#64 := by zero_24Blocks 4 steps 4 returns 0x221dcc#64
theorem ms5 : ZerosTo 5 6 0x221dcc#64 0x221ddc#64 := by zero_24Blocks 5 steps 4 returns 0x221ddc#64
theorem ms6 : ZerosTo 6 7 0x221ddc#64 0x221dec#64 := by zero_24Blocks 6 steps 4 returns 0x221dec#64
theorem ms7 : ZerosTo 7 8 0x221dec#64 0x221dfc#64 := by zero_24Blocks 7 steps 4 returns 0x221dfc#64
theorem ms8 : ZerosTo 8 9 0x221dfc#64 0x221e0c#64 := by zero_24Blocks 8 steps 4 returns 0x221e0c#64
theorem ms9 : ZerosTo 9 10 0x221e0c#64 0x221e1c#64 := by zero_24Blocks 9 steps 4 returns 0x221e1c#64
theorem ms10 : ZerosTo 10 11 0x221e1c#64 0x221e2c#64 := by zero_24Blocks 10 steps 4 returns 0x221e2c#64
theorem ms11 : ZerosTo 11 12 0x221e2c#64 0x221e3c#64 := by zero_24Blocks 11 steps 4 returns 0x221e3c#64
theorem ms12 : ZerosTo 12 13 0x221e3c#64 0x221e4c#64 := by zero_24Blocks 12 steps 4 returns 0x221e4c#64
theorem ms13 : ZerosTo 13 14 0x221e4c#64 0x221e5c#64 := by zero_24Blocks 13 steps 4 returns 0x221e5c#64
theorem ms14 : ZerosTo 14 15 0x221e5c#64 0x221e6c#64 := by zero_24Blocks 14 steps 4 returns 0x221e6c#64
theorem ms15 : ZerosTo 15 16 0x221e6c#64 0x221e7c#64 := by zero_24Blocks 15 steps 4 returns 0x221e7c#64
theorem ms16 : ZerosTo 16 17 0x221e7c#64 0x221e8c#64 := by zero_24Blocks 16 steps 4 returns 0x221e8c#64
theorem ms17 : ZerosTo 17 18 0x221e8c#64 0x221e9c#64 := by zero_24Blocks 17 steps 4 returns 0x221e9c#64
theorem ms18 : ZerosTo 18 19 0x221e9c#64 0x221eac#64 := by zero_24Blocks 18 steps 4 returns 0x221eac#64
theorem ms19 : ZerosTo 19 20 0x221eac#64 0x221ebc#64 := by zero_24Blocks 19 steps 4 returns 0x221ebc#64
theorem ms20 : ZerosTo 20 21 0x221ebc#64 0x221ecc#64 := by zero_24Blocks 20 steps 4 returns 0x221ecc#64
theorem ms21 : ZerosTo 21 22 0x221ecc#64 0x221edc#64 := by zero_24Blocks 21 steps 4 returns 0x221edc#64
theorem ms22 : ZerosTo 22 23 0x221edc#64 0x221eec#64 := by zero_24Blocks 22 steps 4 returns 0x221eec#64
theorem ms23 : ZerosTo 23 24 0x221eec#64 0x221efc#64 := by zero_24Blocks 23 steps 4 returns 0x221efc#64
theorem ms24 : ZerosTo 24 25 0x221efc#64 0x221f0c#64 := by zero_24Blocks 24 steps 4 returns 0x221f0c#64
theorem ms25 : ZerosTo 25 26 0x221f0c#64 0x221f1c#64 := by zero_24Blocks 25 steps 4 returns 0x221f1c#64
theorem ms26 : ZerosTo 26 27 0x221f1c#64 0x221f2c#64 := by zero_24Blocks 26 steps 4 returns 0x221f2c#64
theorem ms27 : ZerosTo 27 28 0x221f2c#64 0x221f3c#64 := by zero_24Blocks 27 steps 4 returns 0x221f3c#64
theorem ms28 : ZerosTo 28 29 0x221f3c#64 0x221f4c#64 := by zero_24Blocks 28 steps 4 returns 0x221f4c#64
theorem ms29 : ZerosTo 29 30 0x221f4c#64 0x221f5c#64 := by zero_24Blocks 29 steps 4 returns 0x221f5c#64
theorem ms30 : ZerosTo 30 31 0x221f5c#64 0x221f6c#64 := by zero_24Blocks 30 steps 4 returns 0x221f6c#64
theorem ms31 : ZerosTo 31 32 0x221f6c#64 0x221f7c#64 := by zero_24Blocks 31 steps 4 returns 0x221f7c#64
theorem ms32 : ZerosTo 32 33 0x221f7c#64 0x221f8c#64 := by zero_24Blocks 32 steps 4 returns 0x221f8c#64
theorem ms33 : ZerosTo 33 34 0x221f8c#64 0x221f9c#64 := by zero_24Blocks 33 steps 4 returns 0x221f9c#64
theorem ms34 : ZerosTo 34 35 0x221f9c#64 0x221fac#64 := by zero_24Blocks 34 steps 4 returns 0x221fac#64
theorem ms35 : ZerosTo 35 36 0x221fac#64 0x221fbc#64 := by zero_24Blocks 35 steps 4 returns 0x221fbc#64
theorem ms36 : ZerosTo 36 37 0x221fbc#64 0x221fcc#64 := by zero_24Blocks 36 steps 4 returns 0x221fcc#64
theorem ms37 : ZerosTo 37 38 0x221fcc#64 0x221fdc#64 := by zero_24Blocks 37 steps 4 returns 0x221fdc#64
theorem ms38 : ZerosTo 38 39 0x221fdc#64 0x221fec#64 := by zero_24Blocks 38 steps 4 returns 0x221fec#64
theorem ms39 : ZerosTo 39 40 0x221fec#64 0x221ffc#64 := by zero_24Blocks 39 steps 4 returns 0x221ffc#64
theorem ms40 : ZerosTo 40 41 0x221ffc#64 0x22200c#64 := by zero_24Blocks 40 steps 4 returns 0x22200c#64
theorem ms41 : ZerosTo 41 42 0x22200c#64 0x22201c#64 := by zero_24Blocks 41 steps 4 returns 0x22201c#64
theorem ms42 : ZerosTo 42 43 0x22201c#64 0x22202c#64 := by zero_24Blocks 42 steps 4 returns 0x22202c#64
theorem ms43 : ZerosTo 43 44 0x22202c#64 0x22203c#64 := by zero_24Blocks 43 steps 4 returns 0x22203c#64
theorem ms44 : ZerosTo 44 45 0x22203c#64 0x22204c#64 := by zero_24Blocks 44 steps 4 returns 0x22204c#64
theorem ms45 : ZerosTo 45 46 0x22204c#64 0x22205c#64 := by zero_24Blocks 45 steps 4 returns 0x22205c#64
theorem ms46 : ZerosTo 46 47 0x22205c#64 0x22206c#64 := by zero_24Blocks 46 steps 4 returns 0x22206c#64
theorem ms47 : ZerosTo 47 48 0x22206c#64 0x22207c#64 := by zero_24Blocks 47 steps 4 returns 0x22207c#64
theorem ms48 : ZerosTo 48 49 0x22207c#64 0x22208c#64 := by zero_24Blocks 48 steps 4 returns 0x22208c#64
theorem ms49 : ZerosTo 49 50 0x22208c#64 0x22209c#64 := by zero_24Blocks 49 steps 4 returns 0x22209c#64
theorem ms50 : ZerosTo 50 51 0x22209c#64 0x2220ac#64 := by zero_24Blocks 50 steps 4 returns 0x2220ac#64
theorem ms51 : ZerosTo 51 52 0x2220ac#64 0x2220bc#64 := by zero_24Blocks 51 steps 4 returns 0x2220bc#64
theorem ms52 : ZerosTo 52 53 0x2220bc#64 0x2220cc#64 := by zero_24Blocks 52 steps 4 returns 0x2220cc#64
theorem ms53 : ZerosTo 53 54 0x2220cc#64 0x2220dc#64 := by zero_24Blocks 53 steps 4 returns 0x2220dc#64
theorem ms54 : ZerosTo 54 55 0x2220dc#64 0x2220ec#64 := by zero_24Blocks 54 steps 4 returns 0x2220ec#64
theorem ms55 : ZerosTo 55 56 0x2220ec#64 0x2220fc#64 := by zero_24Blocks 55 steps 4 returns 0x2220fc#64
theorem ms56 : ZerosTo 56 57 0x2220fc#64 0x22210c#64 := by zero_24Blocks 56 steps 4 returns 0x22210c#64
theorem ms57 : ZerosTo 57 58 0x22210c#64 0x22211c#64 := by zero_24Blocks 57 steps 4 returns 0x22211c#64
theorem ms58 : ZerosTo 58 59 0x22211c#64 0x22212c#64 := by zero_24Blocks 58 steps 4 returns 0x22212c#64
theorem ms59 : ZerosTo 59 60 0x22212c#64 0x22213c#64 := by zero_24Blocks 59 steps 4 returns 0x22213c#64
theorem ms60 : ZerosTo 60 61 0x22213c#64 0x22214c#64 := by zero_24Blocks 60 steps 4 returns 0x22214c#64
theorem ms61 : ZerosTo 61 62 0x22214c#64 0x22215c#64 := by zero_24Blocks 61 steps 4 returns 0x22215c#64
theorem ms62 : ZerosTo 62 63 0x22215c#64 0x22216c#64 := by zero_24Blocks 62 steps 4 returns 0x22216c#64
theorem ms63 : ZerosTo 63 64 0x22216c#64 0x22217c#64 := by zero_24Blocks 63 steps 4 returns 0x22217c#64
theorem ms64 : ZerosTo 64 65 0x22217c#64 0x22218c#64 := by zero_24Blocks 64 steps 4 returns 0x22218c#64
theorem ms65 : ZerosTo 65 66 0x22218c#64 0x2221a0#64 := by zero_24Blocks 65 steps 5 returns 0x2221a0#64
theorem ms66 : ZerosTo 66 67 0x2221a0#64 0x2221b4#64 := by zero_24Blocks 66 steps 5 returns 0x2221b4#64
theorem ms67 : ZerosTo 67 68 0x2221b4#64 0x2221c8#64 := by zero_24Blocks 67 steps 5 returns 0x2221c8#64
theorem ms68 : ZerosTo 68 69 0x2221c8#64 0x2221dc#64 := by zero_24Blocks 68 steps 5 returns 0x2221dc#64
theorem ms69 : ZerosTo 69 70 0x2221dc#64 0x2221f0#64 := by zero_24Blocks 69 steps 5 returns 0x2221f0#64
theorem ms70 : ZerosTo 70 71 0x2221f0#64 0x222204#64 := by zero_24Blocks 70 steps 5 returns 0x222204#64
theorem ms71 : ZerosTo 71 72 0x222204#64 0x222218#64 := by zero_24Blocks 71 steps 5 returns 0x222218#64
theorem ms72 : ZerosTo 72 73 0x222218#64 0x22222c#64 := by zero_24Blocks 72 steps 5 returns 0x22222c#64
theorem ms73 : ZerosTo 73 74 0x22222c#64 0x222240#64 := by zero_24Blocks 73 steps 5 returns 0x222240#64
theorem ms74 : ZerosTo 74 75 0x222240#64 0x222254#64 := by zero_24Blocks 74 steps 5 returns 0x222254#64
theorem ms75 : ZerosTo 75 76 0x222254#64 0x222268#64 := by zero_24Blocks 75 steps 5 returns 0x222268#64
theorem ms76 : ZerosTo 76 77 0x222268#64 0x22227c#64 := by zero_24Blocks 76 steps 5 returns 0x22227c#64
theorem ms77 : ZerosTo 77 78 0x22227c#64 0x222290#64 := by zero_24Blocks 77 steps 5 returns 0x222290#64
theorem ms78 : ZerosTo 78 79 0x222290#64 0x2222a4#64 := by zero_24Blocks 78 steps 5 returns 0x2222a4#64
theorem ms79 : ZerosTo 79 80 0x2222a4#64 0x2222b8#64 := by zero_24Blocks 79 steps 5 returns 0x2222b8#64
theorem ms80 : ZerosTo 80 81 0x2222b8#64 0x2222cc#64 := by zero_24Blocks 80 steps 5 returns 0x2222cc#64
theorem ms81 : ZerosTo 81 82 0x2222cc#64 0x2222e0#64 := by zero_24Blocks 81 steps 5 returns 0x2222e0#64
theorem ms82 : ZerosTo 82 83 0x2222e0#64 0x2222f4#64 := by zero_24Blocks 82 steps 5 returns 0x2222f4#64
theorem ms83 : ZerosTo 83 84 0x2222f4#64 0x222308#64 := by zero_24Blocks 83 steps 5 returns 0x222308#64
theorem ms84 : ZerosTo 84 85 0x222308#64 0x22231c#64 := by zero_24Blocks 84 steps 5 returns 0x22231c#64
theorem ms85 : ZerosTo 85 86 0x22231c#64 0x222330#64 := by zero_24Blocks 85 steps 5 returns 0x222330#64
theorem ms86 : ZerosTo 86 87 0x222330#64 0x222344#64 := by zero_24Blocks 86 steps 5 returns 0x222344#64
theorem ms87 : ZerosTo 87 88 0x222344#64 0x222358#64 := by zero_24Blocks 87 steps 5 returns 0x222358#64
theorem ms88 : ZerosTo 88 89 0x222358#64 0x22236c#64 := by zero_24Blocks 88 steps 5 returns 0x22236c#64
theorem ms89 : ZerosTo 89 90 0x22236c#64 0x222380#64 := by zero_24Blocks 89 steps 5 returns 0x222380#64
theorem ms90 : ZerosTo 90 91 0x222380#64 0x222394#64 := by zero_24Blocks 90 steps 5 returns 0x222394#64
theorem ms91 : ZerosTo 91 92 0x222394#64 0x2223a8#64 := by zero_24Blocks 91 steps 5 returns 0x2223a8#64
theorem ms92 : ZerosTo 92 93 0x2223a8#64 0x2223bc#64 := by zero_24Blocks 92 steps 5 returns 0x2223bc#64
theorem ms93 : ZerosTo 93 94 0x2223bc#64 0x2223d0#64 := by zero_24Blocks 93 steps 5 returns 0x2223d0#64
theorem ms94 : ZerosTo 94 95 0x2223d0#64 0x2223e4#64 := by zero_24Blocks 94 steps 5 returns 0x2223e4#64
theorem ms95 : ZerosTo 95 96 0x2223e4#64 0x2223f8#64 := by zero_24Blocks 95 steps 5 returns 0x2223f8#64
theorem ms96 : ZerosTo 96 97 0x2223f8#64 0x22240c#64 := by zero_24Blocks 96 steps 5 returns 0x22240c#64
theorem ms97 : ZerosTo 97 98 0x22240c#64 0x222420#64 := by zero_24Blocks 97 steps 5 returns 0x222420#64
theorem ms98 : ZerosTo 98 99 0x222420#64 0x222434#64 := by zero_24Blocks 98 steps 5 returns 0x222434#64
theorem ms99 : ZerosTo 99 100 0x222434#64 0x222448#64 := by zero_24Blocks 99 steps 5 returns 0x222448#64
theorem ms100 : ZerosTo 100 101 0x222448#64 0x22245c#64 := by zero_24Blocks 100 steps 5 returns 0x22245c#64
theorem ms101 : ZerosTo 101 102 0x22245c#64 0x222470#64 := by zero_24Blocks 101 steps 5 returns 0x222470#64
theorem ms102 : ZerosTo 102 103 0x222470#64 0x222484#64 := by zero_24Blocks 102 steps 5 returns 0x222484#64
theorem ms103 : ZerosTo 103 104 0x222484#64 0x222498#64 := by zero_24Blocks 103 steps 5 returns 0x222498#64
theorem ms104 : ZerosTo 104 105 0x222498#64 0x2224ac#64 := by zero_24Blocks 104 steps 5 returns 0x2224ac#64
theorem ms105 : ZerosTo 105 106 0x2224ac#64 0x2224c0#64 := by zero_24Blocks 105 steps 5 returns 0x2224c0#64
theorem ms106 : ZerosTo 106 107 0x2224c0#64 0x2224d4#64 := by zero_24Blocks 106 steps 5 returns 0x2224d4#64
theorem ms107 : ZerosTo 107 108 0x2224d4#64 0x2224e8#64 := by zero_24Blocks 107 steps 5 returns 0x2224e8#64
theorem ms108 : ZerosTo 108 109 0x2224e8#64 0x2224fc#64 := by zero_24Blocks 108 steps 5 returns 0x2224fc#64
theorem ms109 : ZerosTo 109 110 0x2224fc#64 0x222510#64 := by zero_24Blocks 109 steps 5 returns 0x222510#64
theorem ms110 : ZerosTo 110 111 0x222510#64 0x222524#64 := by zero_24Blocks 110 steps 5 returns 0x222524#64
theorem ms111 : ZerosTo 111 112 0x222524#64 0x222538#64 := by zero_24Blocks 111 steps 5 returns 0x222538#64
theorem ms112 : ZerosTo 112 113 0x222538#64 0x22254c#64 := by zero_24Blocks 112 steps 5 returns 0x22254c#64
theorem ms113 : ZerosTo 113 114 0x22254c#64 0x222560#64 := by zero_24Blocks 113 steps 5 returns 0x222560#64
theorem ms114 : ZerosTo 114 115 0x222560#64 0x222574#64 := by zero_24Blocks 114 steps 5 returns 0x222574#64
theorem ms115 : ZerosTo 115 116 0x222574#64 0x222588#64 := by zero_24Blocks 115 steps 5 returns 0x222588#64
theorem ms116 : ZerosTo 116 117 0x222588#64 0x22259c#64 := by zero_24Blocks 116 steps 5 returns 0x22259c#64
theorem ms117 : ZerosTo 117 118 0x22259c#64 0x2225b0#64 := by zero_24Blocks 117 steps 5 returns 0x2225b0#64
theorem ms118 : ZerosTo 118 119 0x2225b0#64 0x2225c4#64 := by zero_24Blocks 118 steps 5 returns 0x2225c4#64
theorem ms119 : ZerosTo 119 120 0x2225c4#64 0x2225d8#64 := by zero_24Blocks 119 steps 5 returns 0x2225d8#64
theorem ms120 : ZerosTo 120 121 0x2225d8#64 0x2225ec#64 := by zero_24Blocks 120 steps 5 returns 0x2225ec#64
theorem ms121 : ZerosTo 121 122 0x2225ec#64 0x222600#64 := by zero_24Blocks 121 steps 5 returns 0x222600#64
theorem ms122 : ZerosTo 122 123 0x222600#64 0x222614#64 := by zero_24Blocks 122 steps 5 returns 0x222614#64
theorem ms123 : ZerosTo 123 124 0x222614#64 0x222628#64 := by zero_24Blocks 123 steps 5 returns 0x222628#64
theorem ms124 : ZerosTo 124 125 0x222628#64 0x22263c#64 := by zero_24Blocks 124 steps 5 returns 0x22263c#64
theorem ms125 : ZerosTo 125 126 0x22263c#64 0x222650#64 := by zero_24Blocks 125 steps 5 returns 0x222650#64
theorem ms126 : ZerosTo 126 127 0x222650#64 0x222664#64 := by zero_24Blocks 126 steps 5 returns 0x222664#64
theorem ms127 : ZerosTo 127 128 0x222664#64 0x222678#64 := by zero_24Blocks 127 steps 5 returns 0x222678#64

theorem allRows : ZerosTo 2 128 0x221d9c#64 0x222678#64 :=
  (
    (((((ms2.trans (ms3.trans ms4)).trans ((ms5.trans ms6).trans (ms7.trans ms8))).trans (((ms9.trans ms10).trans (ms11.trans ms12)).trans ((ms13.trans ms14).trans (ms15.trans ms16)))).trans ((((ms17.trans ms18).trans (ms19.trans ms20)).trans ((ms21.trans ms22).trans (ms23.trans ms24))).trans (((ms25.trans ms26).trans (ms27.trans ms28)).trans ((ms29.trans ms30).trans (ms31.trans ms32))))).trans
    (((((ms33.trans ms34).trans (ms35.trans ms36)).trans ((ms37.trans ms38).trans (ms39.trans ms40))).trans (((ms41.trans ms42).trans (ms43.trans ms44)).trans ((ms45.trans ms46).trans (ms47.trans ms48)))).trans ((((ms49.trans ms50).trans (ms51.trans ms52)).trans ((ms53.trans ms54).trans (ms55.trans ms56))).trans (((ms57.trans ms58).trans (ms59.trans ms60)).trans ((ms61.trans ms62).trans (ms63.trans ms64)))))).trans
    (((((ms65.trans (ms66.trans ms67)).trans ((ms68.trans ms69).trans (ms70.trans ms71))).trans (((ms72.trans ms73).trans (ms74.trans ms75)).trans ((ms76.trans ms77).trans (ms78.trans ms79)))).trans ((((ms80.trans ms81).trans (ms82.trans ms83)).trans ((ms84.trans ms85).trans (ms86.trans ms87))).trans (((ms88.trans ms89).trans (ms90.trans ms91)).trans ((ms92.trans ms93).trans (ms94.trans ms95))))).trans
    (((((ms96.trans ms97).trans (ms98.trans ms99)).trans ((ms100.trans ms101).trans (ms102.trans ms103))).trans (((ms104.trans ms105).trans (ms106.trans ms107)).trans ((ms108.trans ms109).trans (ms110.trans ms111)))).trans ((((ms112.trans ms113).trans (ms114.trans ms115)).trans ((ms116.trans ms117).trans (ms118.trans ms119))).trans (((ms120.trans ms121).trans (ms122.trans ms123)).trans ((ms124.trans ms125).trans (ms126.trans ms127)))))))

end Harness.Sha2.FBatch24.Blocks
