/- Consecutive calls to the linked memset for the 64-byte rows. -/
import Harness.Sha2.FBatch32Code
import Harness.MemOps
import Harness.Keep
import KeccakBin.Round
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.FBatch32.Blocks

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
    s.readReg64 (.gpr 21#5) = buf →
    (∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → KeepRegs KR s t →
      SepWP Harness.Text.textProg target t (Z buf l ∗ F) post) →
    SepWP Harness.Text.textProg target s (Z buf k ∗ F) post

theorem ZerosTo.trans {k l j : Nat} {p q r : BitVec 64} (a : ZerosTo k l p q)
    (b : ZerosTo l j q r) : ZerosTo k j p r := by
  intro hms s buf F tg post pc run al reg next
  refine a hms s buf F tg post pc run al reg ?_
  intro u pu ru au su ku
  refine b hms u buf F tg post pu ru au ((ku.1 21#5 (by decide)).trans reg) ?_
  intro t pt rt at' st kt
  exact next t pt rt at' (st.trans su) (ku.trans kt)

set_option hygiene false in
macro "batch_32Blocks_keep" : tactic => `(tactic| (
  have hk := Harness.KeepRegs.of_calleeSaved (rs := KR) (by decide) hcs
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [hk.1 r hr]
    simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · rw [hk.2.1]; simp [wp_norm]
  · rw [hk.2.2]; simp [wp_norm]))

set_option hygiene false in
macro "zero_32Blocks " k:num " steps " count:num " returns " pc:term : tactic => `(tactic| (
  intro hms s buf F target post hpc hrun hal hx21 hnext
  have hcode := fBatch32_hasCode
  wp_sym_steps $count
  refine ms_gen hms _ buf $k (by decide) F $pc target post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  intro sf h1 h2 h3 h4 hcs
  refine hnext sf h1 h2 h3 (by rw [h4]; try simp [wp_norm]) ?_
  batch_32Blocks_keep))

theorem ms2 : ZerosTo 2 3 0x22840c#64 0x22841c#64 := by zero_32Blocks 2 steps 4 returns 0x22841c#64
theorem ms3 : ZerosTo 3 4 0x22841c#64 0x22842c#64 := by zero_32Blocks 3 steps 4 returns 0x22842c#64
theorem ms4 : ZerosTo 4 5 0x22842c#64 0x22843c#64 := by zero_32Blocks 4 steps 4 returns 0x22843c#64
theorem ms5 : ZerosTo 5 6 0x22843c#64 0x22844c#64 := by zero_32Blocks 5 steps 4 returns 0x22844c#64
theorem ms6 : ZerosTo 6 7 0x22844c#64 0x22845c#64 := by zero_32Blocks 6 steps 4 returns 0x22845c#64
theorem ms7 : ZerosTo 7 8 0x22845c#64 0x22846c#64 := by zero_32Blocks 7 steps 4 returns 0x22846c#64
theorem ms8 : ZerosTo 8 9 0x22846c#64 0x22847c#64 := by zero_32Blocks 8 steps 4 returns 0x22847c#64
theorem ms9 : ZerosTo 9 10 0x22847c#64 0x22848c#64 := by zero_32Blocks 9 steps 4 returns 0x22848c#64
theorem ms10 : ZerosTo 10 11 0x22848c#64 0x22849c#64 := by zero_32Blocks 10 steps 4 returns 0x22849c#64
theorem ms11 : ZerosTo 11 12 0x22849c#64 0x2284ac#64 := by zero_32Blocks 11 steps 4 returns 0x2284ac#64
theorem ms12 : ZerosTo 12 13 0x2284ac#64 0x2284bc#64 := by zero_32Blocks 12 steps 4 returns 0x2284bc#64
theorem ms13 : ZerosTo 13 14 0x2284bc#64 0x2284cc#64 := by zero_32Blocks 13 steps 4 returns 0x2284cc#64
theorem ms14 : ZerosTo 14 15 0x2284cc#64 0x2284dc#64 := by zero_32Blocks 14 steps 4 returns 0x2284dc#64
theorem ms15 : ZerosTo 15 16 0x2284dc#64 0x2284ec#64 := by zero_32Blocks 15 steps 4 returns 0x2284ec#64
theorem ms16 : ZerosTo 16 17 0x2284ec#64 0x2284fc#64 := by zero_32Blocks 16 steps 4 returns 0x2284fc#64
theorem ms17 : ZerosTo 17 18 0x2284fc#64 0x22850c#64 := by zero_32Blocks 17 steps 4 returns 0x22850c#64
theorem ms18 : ZerosTo 18 19 0x22850c#64 0x22851c#64 := by zero_32Blocks 18 steps 4 returns 0x22851c#64
theorem ms19 : ZerosTo 19 20 0x22851c#64 0x22852c#64 := by zero_32Blocks 19 steps 4 returns 0x22852c#64
theorem ms20 : ZerosTo 20 21 0x22852c#64 0x22853c#64 := by zero_32Blocks 20 steps 4 returns 0x22853c#64
theorem ms21 : ZerosTo 21 22 0x22853c#64 0x22854c#64 := by zero_32Blocks 21 steps 4 returns 0x22854c#64
theorem ms22 : ZerosTo 22 23 0x22854c#64 0x22855c#64 := by zero_32Blocks 22 steps 4 returns 0x22855c#64
theorem ms23 : ZerosTo 23 24 0x22855c#64 0x22856c#64 := by zero_32Blocks 23 steps 4 returns 0x22856c#64
theorem ms24 : ZerosTo 24 25 0x22856c#64 0x22857c#64 := by zero_32Blocks 24 steps 4 returns 0x22857c#64
theorem ms25 : ZerosTo 25 26 0x22857c#64 0x22858c#64 := by zero_32Blocks 25 steps 4 returns 0x22858c#64
theorem ms26 : ZerosTo 26 27 0x22858c#64 0x22859c#64 := by zero_32Blocks 26 steps 4 returns 0x22859c#64
theorem ms27 : ZerosTo 27 28 0x22859c#64 0x2285ac#64 := by zero_32Blocks 27 steps 4 returns 0x2285ac#64
theorem ms28 : ZerosTo 28 29 0x2285ac#64 0x2285bc#64 := by zero_32Blocks 28 steps 4 returns 0x2285bc#64
theorem ms29 : ZerosTo 29 30 0x2285bc#64 0x2285cc#64 := by zero_32Blocks 29 steps 4 returns 0x2285cc#64
theorem ms30 : ZerosTo 30 31 0x2285cc#64 0x2285dc#64 := by zero_32Blocks 30 steps 4 returns 0x2285dc#64
theorem ms31 : ZerosTo 31 32 0x2285dc#64 0x2285ec#64 := by zero_32Blocks 31 steps 4 returns 0x2285ec#64
theorem ms32 : ZerosTo 32 33 0x2285ec#64 0x2285fc#64 := by zero_32Blocks 32 steps 4 returns 0x2285fc#64
theorem ms33 : ZerosTo 33 34 0x2285fc#64 0x22860c#64 := by zero_32Blocks 33 steps 4 returns 0x22860c#64
theorem ms34 : ZerosTo 34 35 0x22860c#64 0x22861c#64 := by zero_32Blocks 34 steps 4 returns 0x22861c#64
theorem ms35 : ZerosTo 35 36 0x22861c#64 0x22862c#64 := by zero_32Blocks 35 steps 4 returns 0x22862c#64
theorem ms36 : ZerosTo 36 37 0x22862c#64 0x22863c#64 := by zero_32Blocks 36 steps 4 returns 0x22863c#64
theorem ms37 : ZerosTo 37 38 0x22863c#64 0x22864c#64 := by zero_32Blocks 37 steps 4 returns 0x22864c#64
theorem ms38 : ZerosTo 38 39 0x22864c#64 0x22865c#64 := by zero_32Blocks 38 steps 4 returns 0x22865c#64
theorem ms39 : ZerosTo 39 40 0x22865c#64 0x22866c#64 := by zero_32Blocks 39 steps 4 returns 0x22866c#64
theorem ms40 : ZerosTo 40 41 0x22866c#64 0x22867c#64 := by zero_32Blocks 40 steps 4 returns 0x22867c#64
theorem ms41 : ZerosTo 41 42 0x22867c#64 0x22868c#64 := by zero_32Blocks 41 steps 4 returns 0x22868c#64
theorem ms42 : ZerosTo 42 43 0x22868c#64 0x22869c#64 := by zero_32Blocks 42 steps 4 returns 0x22869c#64
theorem ms43 : ZerosTo 43 44 0x22869c#64 0x2286ac#64 := by zero_32Blocks 43 steps 4 returns 0x2286ac#64
theorem ms44 : ZerosTo 44 45 0x2286ac#64 0x2286bc#64 := by zero_32Blocks 44 steps 4 returns 0x2286bc#64
theorem ms45 : ZerosTo 45 46 0x2286bc#64 0x2286cc#64 := by zero_32Blocks 45 steps 4 returns 0x2286cc#64
theorem ms46 : ZerosTo 46 47 0x2286cc#64 0x2286dc#64 := by zero_32Blocks 46 steps 4 returns 0x2286dc#64
theorem ms47 : ZerosTo 47 48 0x2286dc#64 0x2286ec#64 := by zero_32Blocks 47 steps 4 returns 0x2286ec#64
theorem ms48 : ZerosTo 48 49 0x2286ec#64 0x2286fc#64 := by zero_32Blocks 48 steps 4 returns 0x2286fc#64
theorem ms49 : ZerosTo 49 50 0x2286fc#64 0x22870c#64 := by zero_32Blocks 49 steps 4 returns 0x22870c#64
theorem ms50 : ZerosTo 50 51 0x22870c#64 0x22871c#64 := by zero_32Blocks 50 steps 4 returns 0x22871c#64
theorem ms51 : ZerosTo 51 52 0x22871c#64 0x22872c#64 := by zero_32Blocks 51 steps 4 returns 0x22872c#64
theorem ms52 : ZerosTo 52 53 0x22872c#64 0x22873c#64 := by zero_32Blocks 52 steps 4 returns 0x22873c#64
theorem ms53 : ZerosTo 53 54 0x22873c#64 0x22874c#64 := by zero_32Blocks 53 steps 4 returns 0x22874c#64
theorem ms54 : ZerosTo 54 55 0x22874c#64 0x22875c#64 := by zero_32Blocks 54 steps 4 returns 0x22875c#64
theorem ms55 : ZerosTo 55 56 0x22875c#64 0x22876c#64 := by zero_32Blocks 55 steps 4 returns 0x22876c#64
theorem ms56 : ZerosTo 56 57 0x22876c#64 0x22877c#64 := by zero_32Blocks 56 steps 4 returns 0x22877c#64
theorem ms57 : ZerosTo 57 58 0x22877c#64 0x22878c#64 := by zero_32Blocks 57 steps 4 returns 0x22878c#64
theorem ms58 : ZerosTo 58 59 0x22878c#64 0x22879c#64 := by zero_32Blocks 58 steps 4 returns 0x22879c#64
theorem ms59 : ZerosTo 59 60 0x22879c#64 0x2287ac#64 := by zero_32Blocks 59 steps 4 returns 0x2287ac#64
theorem ms60 : ZerosTo 60 61 0x2287ac#64 0x2287bc#64 := by zero_32Blocks 60 steps 4 returns 0x2287bc#64
theorem ms61 : ZerosTo 61 62 0x2287bc#64 0x2287cc#64 := by zero_32Blocks 61 steps 4 returns 0x2287cc#64
theorem ms62 : ZerosTo 62 63 0x2287cc#64 0x2287dc#64 := by zero_32Blocks 62 steps 4 returns 0x2287dc#64
theorem ms63 : ZerosTo 63 64 0x2287dc#64 0x2287ec#64 := by zero_32Blocks 63 steps 4 returns 0x2287ec#64
theorem ms64 : ZerosTo 64 65 0x2287ec#64 0x2287fc#64 := by zero_32Blocks 64 steps 4 returns 0x2287fc#64
theorem ms65 : ZerosTo 65 66 0x2287fc#64 0x228810#64 := by zero_32Blocks 65 steps 5 returns 0x228810#64
theorem ms66 : ZerosTo 66 67 0x228810#64 0x228824#64 := by zero_32Blocks 66 steps 5 returns 0x228824#64
theorem ms67 : ZerosTo 67 68 0x228824#64 0x228838#64 := by zero_32Blocks 67 steps 5 returns 0x228838#64
theorem ms68 : ZerosTo 68 69 0x228838#64 0x22884c#64 := by zero_32Blocks 68 steps 5 returns 0x22884c#64
theorem ms69 : ZerosTo 69 70 0x22884c#64 0x228860#64 := by zero_32Blocks 69 steps 5 returns 0x228860#64
theorem ms70 : ZerosTo 70 71 0x228860#64 0x228874#64 := by zero_32Blocks 70 steps 5 returns 0x228874#64
theorem ms71 : ZerosTo 71 72 0x228874#64 0x228888#64 := by zero_32Blocks 71 steps 5 returns 0x228888#64
theorem ms72 : ZerosTo 72 73 0x228888#64 0x22889c#64 := by zero_32Blocks 72 steps 5 returns 0x22889c#64
theorem ms73 : ZerosTo 73 74 0x22889c#64 0x2288b0#64 := by zero_32Blocks 73 steps 5 returns 0x2288b0#64
theorem ms74 : ZerosTo 74 75 0x2288b0#64 0x2288c4#64 := by zero_32Blocks 74 steps 5 returns 0x2288c4#64
theorem ms75 : ZerosTo 75 76 0x2288c4#64 0x2288d8#64 := by zero_32Blocks 75 steps 5 returns 0x2288d8#64
theorem ms76 : ZerosTo 76 77 0x2288d8#64 0x2288ec#64 := by zero_32Blocks 76 steps 5 returns 0x2288ec#64
theorem ms77 : ZerosTo 77 78 0x2288ec#64 0x228900#64 := by zero_32Blocks 77 steps 5 returns 0x228900#64
theorem ms78 : ZerosTo 78 79 0x228900#64 0x228914#64 := by zero_32Blocks 78 steps 5 returns 0x228914#64
theorem ms79 : ZerosTo 79 80 0x228914#64 0x228928#64 := by zero_32Blocks 79 steps 5 returns 0x228928#64
theorem ms80 : ZerosTo 80 81 0x228928#64 0x22893c#64 := by zero_32Blocks 80 steps 5 returns 0x22893c#64
theorem ms81 : ZerosTo 81 82 0x22893c#64 0x228950#64 := by zero_32Blocks 81 steps 5 returns 0x228950#64
theorem ms82 : ZerosTo 82 83 0x228950#64 0x228964#64 := by zero_32Blocks 82 steps 5 returns 0x228964#64
theorem ms83 : ZerosTo 83 84 0x228964#64 0x228978#64 := by zero_32Blocks 83 steps 5 returns 0x228978#64
theorem ms84 : ZerosTo 84 85 0x228978#64 0x22898c#64 := by zero_32Blocks 84 steps 5 returns 0x22898c#64
theorem ms85 : ZerosTo 85 86 0x22898c#64 0x2289a0#64 := by zero_32Blocks 85 steps 5 returns 0x2289a0#64
theorem ms86 : ZerosTo 86 87 0x2289a0#64 0x2289b4#64 := by zero_32Blocks 86 steps 5 returns 0x2289b4#64
theorem ms87 : ZerosTo 87 88 0x2289b4#64 0x2289c8#64 := by zero_32Blocks 87 steps 5 returns 0x2289c8#64
theorem ms88 : ZerosTo 88 89 0x2289c8#64 0x2289dc#64 := by zero_32Blocks 88 steps 5 returns 0x2289dc#64
theorem ms89 : ZerosTo 89 90 0x2289dc#64 0x2289f0#64 := by zero_32Blocks 89 steps 5 returns 0x2289f0#64
theorem ms90 : ZerosTo 90 91 0x2289f0#64 0x228a04#64 := by zero_32Blocks 90 steps 5 returns 0x228a04#64
theorem ms91 : ZerosTo 91 92 0x228a04#64 0x228a18#64 := by zero_32Blocks 91 steps 5 returns 0x228a18#64
theorem ms92 : ZerosTo 92 93 0x228a18#64 0x228a2c#64 := by zero_32Blocks 92 steps 5 returns 0x228a2c#64
theorem ms93 : ZerosTo 93 94 0x228a2c#64 0x228a40#64 := by zero_32Blocks 93 steps 5 returns 0x228a40#64
theorem ms94 : ZerosTo 94 95 0x228a40#64 0x228a54#64 := by zero_32Blocks 94 steps 5 returns 0x228a54#64
theorem ms95 : ZerosTo 95 96 0x228a54#64 0x228a68#64 := by zero_32Blocks 95 steps 5 returns 0x228a68#64
theorem ms96 : ZerosTo 96 97 0x228a68#64 0x228a7c#64 := by zero_32Blocks 96 steps 5 returns 0x228a7c#64
theorem ms97 : ZerosTo 97 98 0x228a7c#64 0x228a90#64 := by zero_32Blocks 97 steps 5 returns 0x228a90#64
theorem ms98 : ZerosTo 98 99 0x228a90#64 0x228aa4#64 := by zero_32Blocks 98 steps 5 returns 0x228aa4#64
theorem ms99 : ZerosTo 99 100 0x228aa4#64 0x228ab8#64 := by zero_32Blocks 99 steps 5 returns 0x228ab8#64
theorem ms100 : ZerosTo 100 101 0x228ab8#64 0x228acc#64 := by zero_32Blocks 100 steps 5 returns 0x228acc#64
theorem ms101 : ZerosTo 101 102 0x228acc#64 0x228ae0#64 := by zero_32Blocks 101 steps 5 returns 0x228ae0#64
theorem ms102 : ZerosTo 102 103 0x228ae0#64 0x228af4#64 := by zero_32Blocks 102 steps 5 returns 0x228af4#64
theorem ms103 : ZerosTo 103 104 0x228af4#64 0x228b08#64 := by zero_32Blocks 103 steps 5 returns 0x228b08#64
theorem ms104 : ZerosTo 104 105 0x228b08#64 0x228b1c#64 := by zero_32Blocks 104 steps 5 returns 0x228b1c#64
theorem ms105 : ZerosTo 105 106 0x228b1c#64 0x228b30#64 := by zero_32Blocks 105 steps 5 returns 0x228b30#64
theorem ms106 : ZerosTo 106 107 0x228b30#64 0x228b44#64 := by zero_32Blocks 106 steps 5 returns 0x228b44#64
theorem ms107 : ZerosTo 107 108 0x228b44#64 0x228b58#64 := by zero_32Blocks 107 steps 5 returns 0x228b58#64
theorem ms108 : ZerosTo 108 109 0x228b58#64 0x228b6c#64 := by zero_32Blocks 108 steps 5 returns 0x228b6c#64
theorem ms109 : ZerosTo 109 110 0x228b6c#64 0x228b80#64 := by zero_32Blocks 109 steps 5 returns 0x228b80#64
theorem ms110 : ZerosTo 110 111 0x228b80#64 0x228b94#64 := by zero_32Blocks 110 steps 5 returns 0x228b94#64
theorem ms111 : ZerosTo 111 112 0x228b94#64 0x228ba8#64 := by zero_32Blocks 111 steps 5 returns 0x228ba8#64
theorem ms112 : ZerosTo 112 113 0x228ba8#64 0x228bbc#64 := by zero_32Blocks 112 steps 5 returns 0x228bbc#64
theorem ms113 : ZerosTo 113 114 0x228bbc#64 0x228bd0#64 := by zero_32Blocks 113 steps 5 returns 0x228bd0#64
theorem ms114 : ZerosTo 114 115 0x228bd0#64 0x228be4#64 := by zero_32Blocks 114 steps 5 returns 0x228be4#64
theorem ms115 : ZerosTo 115 116 0x228be4#64 0x228bf8#64 := by zero_32Blocks 115 steps 5 returns 0x228bf8#64
theorem ms116 : ZerosTo 116 117 0x228bf8#64 0x228c0c#64 := by zero_32Blocks 116 steps 5 returns 0x228c0c#64
theorem ms117 : ZerosTo 117 118 0x228c0c#64 0x228c20#64 := by zero_32Blocks 117 steps 5 returns 0x228c20#64
theorem ms118 : ZerosTo 118 119 0x228c20#64 0x228c34#64 := by zero_32Blocks 118 steps 5 returns 0x228c34#64
theorem ms119 : ZerosTo 119 120 0x228c34#64 0x228c48#64 := by zero_32Blocks 119 steps 5 returns 0x228c48#64
theorem ms120 : ZerosTo 120 121 0x228c48#64 0x228c5c#64 := by zero_32Blocks 120 steps 5 returns 0x228c5c#64
theorem ms121 : ZerosTo 121 122 0x228c5c#64 0x228c70#64 := by zero_32Blocks 121 steps 5 returns 0x228c70#64
theorem ms122 : ZerosTo 122 123 0x228c70#64 0x228c84#64 := by zero_32Blocks 122 steps 5 returns 0x228c84#64
theorem ms123 : ZerosTo 123 124 0x228c84#64 0x228c98#64 := by zero_32Blocks 123 steps 5 returns 0x228c98#64
theorem ms124 : ZerosTo 124 125 0x228c98#64 0x228cac#64 := by zero_32Blocks 124 steps 5 returns 0x228cac#64
theorem ms125 : ZerosTo 125 126 0x228cac#64 0x228cc0#64 := by zero_32Blocks 125 steps 5 returns 0x228cc0#64
theorem ms126 : ZerosTo 126 127 0x228cc0#64 0x228cd4#64 := by zero_32Blocks 126 steps 5 returns 0x228cd4#64
theorem ms127 : ZerosTo 127 128 0x228cd4#64 0x228ce8#64 := by zero_32Blocks 127 steps 5 returns 0x228ce8#64

theorem allRows : ZerosTo 2 128 0x22840c#64 0x228ce8#64 :=
  (
    (((((ms2.trans (ms3.trans ms4)).trans ((ms5.trans ms6).trans (ms7.trans ms8))).trans (((ms9.trans ms10).trans (ms11.trans ms12)).trans ((ms13.trans ms14).trans (ms15.trans ms16)))).trans ((((ms17.trans ms18).trans (ms19.trans ms20)).trans ((ms21.trans ms22).trans (ms23.trans ms24))).trans (((ms25.trans ms26).trans (ms27.trans ms28)).trans ((ms29.trans ms30).trans (ms31.trans ms32))))).trans
    (((((ms33.trans ms34).trans (ms35.trans ms36)).trans ((ms37.trans ms38).trans (ms39.trans ms40))).trans (((ms41.trans ms42).trans (ms43.trans ms44)).trans ((ms45.trans ms46).trans (ms47.trans ms48)))).trans ((((ms49.trans ms50).trans (ms51.trans ms52)).trans ((ms53.trans ms54).trans (ms55.trans ms56))).trans (((ms57.trans ms58).trans (ms59.trans ms60)).trans ((ms61.trans ms62).trans (ms63.trans ms64)))))).trans
    (((((ms65.trans (ms66.trans ms67)).trans ((ms68.trans ms69).trans (ms70.trans ms71))).trans (((ms72.trans ms73).trans (ms74.trans ms75)).trans ((ms76.trans ms77).trans (ms78.trans ms79)))).trans ((((ms80.trans ms81).trans (ms82.trans ms83)).trans ((ms84.trans ms85).trans (ms86.trans ms87))).trans (((ms88.trans ms89).trans (ms90.trans ms91)).trans ((ms92.trans ms93).trans (ms94.trans ms95))))).trans
    (((((ms96.trans ms97).trans (ms98.trans ms99)).trans ((ms100.trans ms101).trans (ms102.trans ms103))).trans (((ms104.trans ms105).trans (ms106.trans ms107)).trans ((ms108.trans ms109).trans (ms110.trans ms111)))).trans ((((ms112.trans ms113).trans (ms114.trans ms115)).trans ((ms116.trans ms117).trans (ms118.trans ms119))).trans (((ms120.trans ms121).trans (ms122.trans ms123)).trans ((ms124.trans ms125).trans (ms126.trans ms127)))))))

end Harness.Sha2.FBatch32.Blocks
