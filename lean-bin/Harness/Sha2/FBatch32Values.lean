/- Consecutive calls to the linked memset for the 32-byte rows. -/
import Harness.Sha2.FBatch32Code
import Harness.MemOps
import Harness.Keep
import KeccakBin.Round
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.FBatch32.Values

arm64_proof_prelude

/-- The callee-saved general registers. -/
abbrev KR : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- The buffer at buf with its first k blocks zeroed. -/
abbrev Z (buf : BitVec 64) (k : Nat) : SepProp :=
  (buf ↦ₛ List.replicate (32 * k) 0#8) ∗
    memRegion (buf + BitVec.ofNat 64 (32 * k)) (4096 - 32 * k)

/-- memset of block k. -/
theorem ms_gen (hms : MemsetOk) (s : State) (buf : BitVec 64) (k : Nat) (hk : k < 128)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = buf + BitVec.ofNat 64 (32 * k))
    (hx1 : (s.readReg32 .x1).truncate 8 = 0#8) (hx2 : s.readReg64 .x2 = 32#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf (Z buf (k + 1) ∗ F) post) :
    SepWP Harness.Text.textProg target s (Z buf k ∗ F) post := by
  simp only [Z]
  rw [memRegion_split' (n := 32) (k := 4096 - 32 * (k + 1))
    (b' := buf + BitVec.ofNat 64 (32 * (k + 1))) (by omega)
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]) (by omega)]
  refine KeccakBin.Round.sepWP_of_pre_eq (P' := memRegion (buf + BitVec.ofNat 64 (32 * k)) 32 ∗
    ((buf ↦ₛ List.replicate (32 * k) 0#8) ∗
      memRegion (buf + BitVec.ofNat 64 (32 * (k + 1))) (4096 - 32 * (k + 1)) ∗ F)) (by ac_rfl) ?_
  refine call_memset hms s _ 0#8 32 (by decide) _ ret target post hpc hrun hal hlr hx0 hx1 hx2 ?_
  intro sf h1 h2 h3 h4 h5 _
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext sf h1 h2 h3 h4 h5)
  simp only [Z]
  rw [show 32 * (k + 1) = 32 * k + 32 by omega, List.replicate_add, pointsToBytes_append,
    List.length_replicate]
  ac_rfl

/-- Effect of one or more consecutive unrolled memset calls. -/
def ZerosTo (k l : Nat) (pc ret : BitVec 64) : Prop :=
  ∀ (_hms : MemsetOk) (s : State) (buf : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 28#5) = buf →
    (∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → KeepRegs KR s t →
      SepWP Harness.Text.textProg target t (Z buf l ∗ F) post) →
    SepWP Harness.Text.textProg target s (Z buf k ∗ F) post

theorem ZerosTo.trans {k l j : Nat} {p q r : BitVec 64} (a : ZerosTo k l p q)
    (b : ZerosTo l j q r) : ZerosTo k j p r := by
  intro hms s buf F tg post pc run al reg next
  refine a hms s buf F tg post pc run al reg ?_
  intro u pu ru au su ku
  refine b hms u buf F tg post pu ru au ((ku.1 28#5 (by decide)).trans reg) ?_
  intro t pt rt at' st kt
  exact next t pt rt at' (st.trans su) (ku.trans kt)

set_option hygiene false in
macro "batch_32Values_keep" : tactic => `(tactic| (
  have hk := Harness.KeepRegs.of_calleeSaved (rs := KR) (by decide) hcs
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [hk.1 r hr]
    simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · rw [hk.2.1]; simp [wp_norm]
  · rw [hk.2.2]; simp [wp_norm]))

set_option hygiene false in
macro "zero_32Values " k:num " steps " count:num " returns " pc:term : tactic => `(tactic| (
  intro hms s buf F target post hpc hrun hal hx28 hnext
  have hcode := fBatch32_hasCode
  wp_sym_steps $count
  refine ms_gen hms _ buf $k (by decide) F $pc target post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  intro sf h1 h2 h3 h4 hcs
  refine hnext sf h1 h2 h3 (by rw [h4]; try simp [wp_norm]) ?_
  batch_32Values_keep))

theorem ms2 : ZerosTo 2 3 0x228fa8#64 0x228fb8#64 := by zero_32Values 2 steps 4 returns 0x228fb8#64
theorem ms3 : ZerosTo 3 4 0x228fb8#64 0x228fc8#64 := by zero_32Values 3 steps 4 returns 0x228fc8#64
theorem ms4 : ZerosTo 4 5 0x228fc8#64 0x228fd8#64 := by zero_32Values 4 steps 4 returns 0x228fd8#64
theorem ms5 : ZerosTo 5 6 0x228fd8#64 0x228fe8#64 := by zero_32Values 5 steps 4 returns 0x228fe8#64
theorem ms6 : ZerosTo 6 7 0x228fe8#64 0x228ff8#64 := by zero_32Values 6 steps 4 returns 0x228ff8#64
theorem ms7 : ZerosTo 7 8 0x228ff8#64 0x229008#64 := by zero_32Values 7 steps 4 returns 0x229008#64
theorem ms8 : ZerosTo 8 9 0x229008#64 0x229018#64 := by zero_32Values 8 steps 4 returns 0x229018#64
theorem ms9 : ZerosTo 9 10 0x229018#64 0x229028#64 := by zero_32Values 9 steps 4 returns 0x229028#64
theorem ms10 : ZerosTo 10 11 0x229028#64 0x229038#64 := by zero_32Values 10 steps 4 returns 0x229038#64
theorem ms11 : ZerosTo 11 12 0x229038#64 0x229048#64 := by zero_32Values 11 steps 4 returns 0x229048#64
theorem ms12 : ZerosTo 12 13 0x229048#64 0x229058#64 := by zero_32Values 12 steps 4 returns 0x229058#64
theorem ms13 : ZerosTo 13 14 0x229058#64 0x229068#64 := by zero_32Values 13 steps 4 returns 0x229068#64
theorem ms14 : ZerosTo 14 15 0x229068#64 0x229078#64 := by zero_32Values 14 steps 4 returns 0x229078#64
theorem ms15 : ZerosTo 15 16 0x229078#64 0x229088#64 := by zero_32Values 15 steps 4 returns 0x229088#64
theorem ms16 : ZerosTo 16 17 0x229088#64 0x229098#64 := by zero_32Values 16 steps 4 returns 0x229098#64
theorem ms17 : ZerosTo 17 18 0x229098#64 0x2290a8#64 := by zero_32Values 17 steps 4 returns 0x2290a8#64
theorem ms18 : ZerosTo 18 19 0x2290a8#64 0x2290b8#64 := by zero_32Values 18 steps 4 returns 0x2290b8#64
theorem ms19 : ZerosTo 19 20 0x2290b8#64 0x2290c8#64 := by zero_32Values 19 steps 4 returns 0x2290c8#64
theorem ms20 : ZerosTo 20 21 0x2290c8#64 0x2290d8#64 := by zero_32Values 20 steps 4 returns 0x2290d8#64
theorem ms21 : ZerosTo 21 22 0x2290d8#64 0x2290e8#64 := by zero_32Values 21 steps 4 returns 0x2290e8#64
theorem ms22 : ZerosTo 22 23 0x2290e8#64 0x2290f8#64 := by zero_32Values 22 steps 4 returns 0x2290f8#64
theorem ms23 : ZerosTo 23 24 0x2290f8#64 0x229108#64 := by zero_32Values 23 steps 4 returns 0x229108#64
theorem ms24 : ZerosTo 24 25 0x229108#64 0x229118#64 := by zero_32Values 24 steps 4 returns 0x229118#64
theorem ms25 : ZerosTo 25 26 0x229118#64 0x229128#64 := by zero_32Values 25 steps 4 returns 0x229128#64
theorem ms26 : ZerosTo 26 27 0x229128#64 0x229138#64 := by zero_32Values 26 steps 4 returns 0x229138#64
theorem ms27 : ZerosTo 27 28 0x229138#64 0x229148#64 := by zero_32Values 27 steps 4 returns 0x229148#64
theorem ms28 : ZerosTo 28 29 0x229148#64 0x229158#64 := by zero_32Values 28 steps 4 returns 0x229158#64
theorem ms29 : ZerosTo 29 30 0x229158#64 0x229168#64 := by zero_32Values 29 steps 4 returns 0x229168#64
theorem ms30 : ZerosTo 30 31 0x229168#64 0x229178#64 := by zero_32Values 30 steps 4 returns 0x229178#64
theorem ms31 : ZerosTo 31 32 0x229178#64 0x229188#64 := by zero_32Values 31 steps 4 returns 0x229188#64
theorem ms32 : ZerosTo 32 33 0x229188#64 0x229198#64 := by zero_32Values 32 steps 4 returns 0x229198#64
theorem ms33 : ZerosTo 33 34 0x229198#64 0x2291a8#64 := by zero_32Values 33 steps 4 returns 0x2291a8#64
theorem ms34 : ZerosTo 34 35 0x2291a8#64 0x2291b8#64 := by zero_32Values 34 steps 4 returns 0x2291b8#64
theorem ms35 : ZerosTo 35 36 0x2291b8#64 0x2291c8#64 := by zero_32Values 35 steps 4 returns 0x2291c8#64
theorem ms36 : ZerosTo 36 37 0x2291c8#64 0x2291d8#64 := by zero_32Values 36 steps 4 returns 0x2291d8#64
theorem ms37 : ZerosTo 37 38 0x2291d8#64 0x2291e8#64 := by zero_32Values 37 steps 4 returns 0x2291e8#64
theorem ms38 : ZerosTo 38 39 0x2291e8#64 0x2291f8#64 := by zero_32Values 38 steps 4 returns 0x2291f8#64
theorem ms39 : ZerosTo 39 40 0x2291f8#64 0x229208#64 := by zero_32Values 39 steps 4 returns 0x229208#64
theorem ms40 : ZerosTo 40 41 0x229208#64 0x229218#64 := by zero_32Values 40 steps 4 returns 0x229218#64
theorem ms41 : ZerosTo 41 42 0x229218#64 0x229228#64 := by zero_32Values 41 steps 4 returns 0x229228#64
theorem ms42 : ZerosTo 42 43 0x229228#64 0x229238#64 := by zero_32Values 42 steps 4 returns 0x229238#64
theorem ms43 : ZerosTo 43 44 0x229238#64 0x229248#64 := by zero_32Values 43 steps 4 returns 0x229248#64
theorem ms44 : ZerosTo 44 45 0x229248#64 0x229258#64 := by zero_32Values 44 steps 4 returns 0x229258#64
theorem ms45 : ZerosTo 45 46 0x229258#64 0x229268#64 := by zero_32Values 45 steps 4 returns 0x229268#64
theorem ms46 : ZerosTo 46 47 0x229268#64 0x229278#64 := by zero_32Values 46 steps 4 returns 0x229278#64
theorem ms47 : ZerosTo 47 48 0x229278#64 0x229288#64 := by zero_32Values 47 steps 4 returns 0x229288#64
theorem ms48 : ZerosTo 48 49 0x229288#64 0x229298#64 := by zero_32Values 48 steps 4 returns 0x229298#64
theorem ms49 : ZerosTo 49 50 0x229298#64 0x2292a8#64 := by zero_32Values 49 steps 4 returns 0x2292a8#64
theorem ms50 : ZerosTo 50 51 0x2292a8#64 0x2292b8#64 := by zero_32Values 50 steps 4 returns 0x2292b8#64
theorem ms51 : ZerosTo 51 52 0x2292b8#64 0x2292c8#64 := by zero_32Values 51 steps 4 returns 0x2292c8#64
theorem ms52 : ZerosTo 52 53 0x2292c8#64 0x2292d8#64 := by zero_32Values 52 steps 4 returns 0x2292d8#64
theorem ms53 : ZerosTo 53 54 0x2292d8#64 0x2292e8#64 := by zero_32Values 53 steps 4 returns 0x2292e8#64
theorem ms54 : ZerosTo 54 55 0x2292e8#64 0x2292f8#64 := by zero_32Values 54 steps 4 returns 0x2292f8#64
theorem ms55 : ZerosTo 55 56 0x2292f8#64 0x229308#64 := by zero_32Values 55 steps 4 returns 0x229308#64
theorem ms56 : ZerosTo 56 57 0x229308#64 0x229318#64 := by zero_32Values 56 steps 4 returns 0x229318#64
theorem ms57 : ZerosTo 57 58 0x229318#64 0x229328#64 := by zero_32Values 57 steps 4 returns 0x229328#64
theorem ms58 : ZerosTo 58 59 0x229328#64 0x229338#64 := by zero_32Values 58 steps 4 returns 0x229338#64
theorem ms59 : ZerosTo 59 60 0x229338#64 0x229348#64 := by zero_32Values 59 steps 4 returns 0x229348#64
theorem ms60 : ZerosTo 60 61 0x229348#64 0x229358#64 := by zero_32Values 60 steps 4 returns 0x229358#64
theorem ms61 : ZerosTo 61 62 0x229358#64 0x229368#64 := by zero_32Values 61 steps 4 returns 0x229368#64
theorem ms62 : ZerosTo 62 63 0x229368#64 0x229378#64 := by zero_32Values 62 steps 4 returns 0x229378#64
theorem ms63 : ZerosTo 63 64 0x229378#64 0x229388#64 := by zero_32Values 63 steps 4 returns 0x229388#64
theorem ms64 : ZerosTo 64 65 0x229388#64 0x229398#64 := by zero_32Values 64 steps 4 returns 0x229398#64
theorem ms65 : ZerosTo 65 66 0x229398#64 0x2293a8#64 := by zero_32Values 65 steps 4 returns 0x2293a8#64
theorem ms66 : ZerosTo 66 67 0x2293a8#64 0x2293b8#64 := by zero_32Values 66 steps 4 returns 0x2293b8#64
theorem ms67 : ZerosTo 67 68 0x2293b8#64 0x2293c8#64 := by zero_32Values 67 steps 4 returns 0x2293c8#64
theorem ms68 : ZerosTo 68 69 0x2293c8#64 0x2293d8#64 := by zero_32Values 68 steps 4 returns 0x2293d8#64
theorem ms69 : ZerosTo 69 70 0x2293d8#64 0x2293e8#64 := by zero_32Values 69 steps 4 returns 0x2293e8#64
theorem ms70 : ZerosTo 70 71 0x2293e8#64 0x2293f8#64 := by zero_32Values 70 steps 4 returns 0x2293f8#64
theorem ms71 : ZerosTo 71 72 0x2293f8#64 0x229408#64 := by zero_32Values 71 steps 4 returns 0x229408#64
theorem ms72 : ZerosTo 72 73 0x229408#64 0x229418#64 := by zero_32Values 72 steps 4 returns 0x229418#64
theorem ms73 : ZerosTo 73 74 0x229418#64 0x229428#64 := by zero_32Values 73 steps 4 returns 0x229428#64
theorem ms74 : ZerosTo 74 75 0x229428#64 0x229438#64 := by zero_32Values 74 steps 4 returns 0x229438#64
theorem ms75 : ZerosTo 75 76 0x229438#64 0x229448#64 := by zero_32Values 75 steps 4 returns 0x229448#64
theorem ms76 : ZerosTo 76 77 0x229448#64 0x229458#64 := by zero_32Values 76 steps 4 returns 0x229458#64
theorem ms77 : ZerosTo 77 78 0x229458#64 0x229468#64 := by zero_32Values 77 steps 4 returns 0x229468#64
theorem ms78 : ZerosTo 78 79 0x229468#64 0x229478#64 := by zero_32Values 78 steps 4 returns 0x229478#64
theorem ms79 : ZerosTo 79 80 0x229478#64 0x229488#64 := by zero_32Values 79 steps 4 returns 0x229488#64
theorem ms80 : ZerosTo 80 81 0x229488#64 0x229498#64 := by zero_32Values 80 steps 4 returns 0x229498#64
theorem ms81 : ZerosTo 81 82 0x229498#64 0x2294a8#64 := by zero_32Values 81 steps 4 returns 0x2294a8#64
theorem ms82 : ZerosTo 82 83 0x2294a8#64 0x2294b8#64 := by zero_32Values 82 steps 4 returns 0x2294b8#64
theorem ms83 : ZerosTo 83 84 0x2294b8#64 0x2294c8#64 := by zero_32Values 83 steps 4 returns 0x2294c8#64
theorem ms84 : ZerosTo 84 85 0x2294c8#64 0x2294d8#64 := by zero_32Values 84 steps 4 returns 0x2294d8#64
theorem ms85 : ZerosTo 85 86 0x2294d8#64 0x2294e8#64 := by zero_32Values 85 steps 4 returns 0x2294e8#64
theorem ms86 : ZerosTo 86 87 0x2294e8#64 0x2294f8#64 := by zero_32Values 86 steps 4 returns 0x2294f8#64
theorem ms87 : ZerosTo 87 88 0x2294f8#64 0x229508#64 := by zero_32Values 87 steps 4 returns 0x229508#64
theorem ms88 : ZerosTo 88 89 0x229508#64 0x229518#64 := by zero_32Values 88 steps 4 returns 0x229518#64
theorem ms89 : ZerosTo 89 90 0x229518#64 0x229528#64 := by zero_32Values 89 steps 4 returns 0x229528#64
theorem ms90 : ZerosTo 90 91 0x229528#64 0x229538#64 := by zero_32Values 90 steps 4 returns 0x229538#64
theorem ms91 : ZerosTo 91 92 0x229538#64 0x229548#64 := by zero_32Values 91 steps 4 returns 0x229548#64
theorem ms92 : ZerosTo 92 93 0x229548#64 0x229558#64 := by zero_32Values 92 steps 4 returns 0x229558#64
theorem ms93 : ZerosTo 93 94 0x229558#64 0x229568#64 := by zero_32Values 93 steps 4 returns 0x229568#64
theorem ms94 : ZerosTo 94 95 0x229568#64 0x229578#64 := by zero_32Values 94 steps 4 returns 0x229578#64
theorem ms95 : ZerosTo 95 96 0x229578#64 0x229588#64 := by zero_32Values 95 steps 4 returns 0x229588#64
theorem ms96 : ZerosTo 96 97 0x229588#64 0x229598#64 := by zero_32Values 96 steps 4 returns 0x229598#64
theorem ms97 : ZerosTo 97 98 0x229598#64 0x2295a8#64 := by zero_32Values 97 steps 4 returns 0x2295a8#64
theorem ms98 : ZerosTo 98 99 0x2295a8#64 0x2295b8#64 := by zero_32Values 98 steps 4 returns 0x2295b8#64
theorem ms99 : ZerosTo 99 100 0x2295b8#64 0x2295c8#64 := by zero_32Values 99 steps 4 returns 0x2295c8#64
theorem ms100 : ZerosTo 100 101 0x2295c8#64 0x2295d8#64 := by zero_32Values 100 steps 4 returns 0x2295d8#64
theorem ms101 : ZerosTo 101 102 0x2295d8#64 0x2295e8#64 := by zero_32Values 101 steps 4 returns 0x2295e8#64
theorem ms102 : ZerosTo 102 103 0x2295e8#64 0x2295f8#64 := by zero_32Values 102 steps 4 returns 0x2295f8#64
theorem ms103 : ZerosTo 103 104 0x2295f8#64 0x229608#64 := by zero_32Values 103 steps 4 returns 0x229608#64
theorem ms104 : ZerosTo 104 105 0x229608#64 0x229618#64 := by zero_32Values 104 steps 4 returns 0x229618#64
theorem ms105 : ZerosTo 105 106 0x229618#64 0x229628#64 := by zero_32Values 105 steps 4 returns 0x229628#64
theorem ms106 : ZerosTo 106 107 0x229628#64 0x229638#64 := by zero_32Values 106 steps 4 returns 0x229638#64
theorem ms107 : ZerosTo 107 108 0x229638#64 0x229648#64 := by zero_32Values 107 steps 4 returns 0x229648#64
theorem ms108 : ZerosTo 108 109 0x229648#64 0x229658#64 := by zero_32Values 108 steps 4 returns 0x229658#64
theorem ms109 : ZerosTo 109 110 0x229658#64 0x229668#64 := by zero_32Values 109 steps 4 returns 0x229668#64
theorem ms110 : ZerosTo 110 111 0x229668#64 0x229678#64 := by zero_32Values 110 steps 4 returns 0x229678#64
theorem ms111 : ZerosTo 111 112 0x229678#64 0x229688#64 := by zero_32Values 111 steps 4 returns 0x229688#64
theorem ms112 : ZerosTo 112 113 0x229688#64 0x229698#64 := by zero_32Values 112 steps 4 returns 0x229698#64
theorem ms113 : ZerosTo 113 114 0x229698#64 0x2296a8#64 := by zero_32Values 113 steps 4 returns 0x2296a8#64
theorem ms114 : ZerosTo 114 115 0x2296a8#64 0x2296b8#64 := by zero_32Values 114 steps 4 returns 0x2296b8#64
theorem ms115 : ZerosTo 115 116 0x2296b8#64 0x2296c8#64 := by zero_32Values 115 steps 4 returns 0x2296c8#64
theorem ms116 : ZerosTo 116 117 0x2296c8#64 0x2296d8#64 := by zero_32Values 116 steps 4 returns 0x2296d8#64
theorem ms117 : ZerosTo 117 118 0x2296d8#64 0x2296e8#64 := by zero_32Values 117 steps 4 returns 0x2296e8#64
theorem ms118 : ZerosTo 118 119 0x2296e8#64 0x2296f8#64 := by zero_32Values 118 steps 4 returns 0x2296f8#64
theorem ms119 : ZerosTo 119 120 0x2296f8#64 0x229708#64 := by zero_32Values 119 steps 4 returns 0x229708#64
theorem ms120 : ZerosTo 120 121 0x229708#64 0x229718#64 := by zero_32Values 120 steps 4 returns 0x229718#64
theorem ms121 : ZerosTo 121 122 0x229718#64 0x229728#64 := by zero_32Values 121 steps 4 returns 0x229728#64
theorem ms122 : ZerosTo 122 123 0x229728#64 0x229738#64 := by zero_32Values 122 steps 4 returns 0x229738#64
theorem ms123 : ZerosTo 123 124 0x229738#64 0x229748#64 := by zero_32Values 123 steps 4 returns 0x229748#64
theorem ms124 : ZerosTo 124 125 0x229748#64 0x229758#64 := by zero_32Values 124 steps 4 returns 0x229758#64
theorem ms125 : ZerosTo 125 126 0x229758#64 0x229768#64 := by zero_32Values 125 steps 4 returns 0x229768#64
theorem ms126 : ZerosTo 126 127 0x229768#64 0x229778#64 := by zero_32Values 126 steps 4 returns 0x229778#64
theorem ms127 : ZerosTo 127 128 0x229778#64 0x229788#64 := by zero_32Values 127 steps 4 returns 0x229788#64

theorem allRows : ZerosTo 2 128 0x228fa8#64 0x229788#64 :=
  (
    (((((ms2.trans (ms3.trans ms4)).trans ((ms5.trans ms6).trans (ms7.trans ms8))).trans (((ms9.trans ms10).trans (ms11.trans ms12)).trans ((ms13.trans ms14).trans (ms15.trans ms16)))).trans ((((ms17.trans ms18).trans (ms19.trans ms20)).trans ((ms21.trans ms22).trans (ms23.trans ms24))).trans (((ms25.trans ms26).trans (ms27.trans ms28)).trans ((ms29.trans ms30).trans (ms31.trans ms32))))).trans
    (((((ms33.trans ms34).trans (ms35.trans ms36)).trans ((ms37.trans ms38).trans (ms39.trans ms40))).trans (((ms41.trans ms42).trans (ms43.trans ms44)).trans ((ms45.trans ms46).trans (ms47.trans ms48)))).trans ((((ms49.trans ms50).trans (ms51.trans ms52)).trans ((ms53.trans ms54).trans (ms55.trans ms56))).trans (((ms57.trans ms58).trans (ms59.trans ms60)).trans ((ms61.trans ms62).trans (ms63.trans ms64)))))).trans
    (((((ms65.trans (ms66.trans ms67)).trans ((ms68.trans ms69).trans (ms70.trans ms71))).trans (((ms72.trans ms73).trans (ms74.trans ms75)).trans ((ms76.trans ms77).trans (ms78.trans ms79)))).trans ((((ms80.trans ms81).trans (ms82.trans ms83)).trans ((ms84.trans ms85).trans (ms86.trans ms87))).trans (((ms88.trans ms89).trans (ms90.trans ms91)).trans ((ms92.trans ms93).trans (ms94.trans ms95))))).trans
    (((((ms96.trans ms97).trans (ms98.trans ms99)).trans ((ms100.trans ms101).trans (ms102.trans ms103))).trans (((ms104.trans ms105).trans (ms106.trans ms107)).trans ((ms108.trans ms109).trans (ms110.trans ms111)))).trans ((((ms112.trans ms113).trans (ms114.trans ms115)).trans ((ms116.trans ms117).trans (ms118.trans ms119))).trans (((ms120.trans ms121).trans (ms122.trans ms123)).trans ((ms124.trans ms125).trans (ms126.trans ms127)))))))

end Harness.Sha2.FBatch32.Values
