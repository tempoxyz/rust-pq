import Harness.Sha2.SkBlocks32Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SkBlocks32
open Harness.Sha2.Kg32
arm64_proof_prelude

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
macro "ms_keep" : tactic => `(tactic| (
  have hk := Harness.KeepRegs.of_calleeSaved (rs := KR) (by decide) hcs
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [hk.1 r hr]
    simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · rw [hk.2.1]; simp [wp_norm]
  · rw [hk.2.2]; simp [wp_norm]))

set_option hygiene false in
macro "zero_at " k:num " steps " count:num " returns " pc:term : tactic => `(tactic| (
  intro hms s buf F target post hpc hrun hal hx19 hnext
  have hcode := skb_hasCode
  wp_sym_steps $count
  refine ms_gen hms _ buf $k (by decide) F $pc target post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  intro sf h1 h2 h3 h4 hcs
  refine hnext sf h1 h2 h3 (by rw [h4]; try simp [wp_norm]) ?_
  ms_keep))

theorem ms2 : ZerosTo 2 3 0x226270#64 0x226280#64 := by zero_at 2 steps 4 returns 0x226280#64
theorem ms3 : ZerosTo 3 4 0x226280#64 0x226290#64 := by zero_at 3 steps 4 returns 0x226290#64
theorem ms4 : ZerosTo 4 5 0x226290#64 0x2262a0#64 := by zero_at 4 steps 4 returns 0x2262a0#64
theorem ms5 : ZerosTo 5 6 0x2262a0#64 0x2262b0#64 := by zero_at 5 steps 4 returns 0x2262b0#64
theorem ms6 : ZerosTo 6 7 0x2262b0#64 0x2262c0#64 := by zero_at 6 steps 4 returns 0x2262c0#64
theorem ms7 : ZerosTo 7 8 0x2262c0#64 0x2262d0#64 := by zero_at 7 steps 4 returns 0x2262d0#64
theorem ms8 : ZerosTo 8 9 0x2262d0#64 0x2262e0#64 := by zero_at 8 steps 4 returns 0x2262e0#64
theorem ms9 : ZerosTo 9 10 0x2262e0#64 0x2262f0#64 := by zero_at 9 steps 4 returns 0x2262f0#64
theorem ms10 : ZerosTo 10 11 0x2262f0#64 0x226300#64 := by zero_at 10 steps 4 returns 0x226300#64
theorem ms11 : ZerosTo 11 12 0x226300#64 0x226310#64 := by zero_at 11 steps 4 returns 0x226310#64
theorem ms12 : ZerosTo 12 13 0x226310#64 0x226320#64 := by zero_at 12 steps 4 returns 0x226320#64
theorem ms13 : ZerosTo 13 14 0x226320#64 0x226330#64 := by zero_at 13 steps 4 returns 0x226330#64
theorem ms14 : ZerosTo 14 15 0x226330#64 0x226340#64 := by zero_at 14 steps 4 returns 0x226340#64
theorem ms15 : ZerosTo 15 16 0x226340#64 0x226350#64 := by zero_at 15 steps 4 returns 0x226350#64
theorem ms16 : ZerosTo 16 17 0x226350#64 0x226360#64 := by zero_at 16 steps 4 returns 0x226360#64
theorem ms17 : ZerosTo 17 18 0x226360#64 0x226370#64 := by zero_at 17 steps 4 returns 0x226370#64
theorem ms18 : ZerosTo 18 19 0x226370#64 0x226380#64 := by zero_at 18 steps 4 returns 0x226380#64
theorem ms19 : ZerosTo 19 20 0x226380#64 0x226390#64 := by zero_at 19 steps 4 returns 0x226390#64
theorem ms20 : ZerosTo 20 21 0x226390#64 0x2263a0#64 := by zero_at 20 steps 4 returns 0x2263a0#64
theorem ms21 : ZerosTo 21 22 0x2263a0#64 0x2263b0#64 := by zero_at 21 steps 4 returns 0x2263b0#64
theorem ms22 : ZerosTo 22 23 0x2263b0#64 0x2263c0#64 := by zero_at 22 steps 4 returns 0x2263c0#64
theorem ms23 : ZerosTo 23 24 0x2263c0#64 0x2263d0#64 := by zero_at 23 steps 4 returns 0x2263d0#64
theorem ms24 : ZerosTo 24 25 0x2263d0#64 0x2263e0#64 := by zero_at 24 steps 4 returns 0x2263e0#64
theorem ms25 : ZerosTo 25 26 0x2263e0#64 0x2263f0#64 := by zero_at 25 steps 4 returns 0x2263f0#64
theorem ms26 : ZerosTo 26 27 0x2263f0#64 0x226400#64 := by zero_at 26 steps 4 returns 0x226400#64
theorem ms27 : ZerosTo 27 28 0x226400#64 0x226410#64 := by zero_at 27 steps 4 returns 0x226410#64
theorem ms28 : ZerosTo 28 29 0x226410#64 0x226420#64 := by zero_at 28 steps 4 returns 0x226420#64
theorem ms29 : ZerosTo 29 30 0x226420#64 0x226430#64 := by zero_at 29 steps 4 returns 0x226430#64
theorem ms30 : ZerosTo 30 31 0x226430#64 0x226440#64 := by zero_at 30 steps 4 returns 0x226440#64
theorem ms31 : ZerosTo 31 32 0x226440#64 0x226450#64 := by zero_at 31 steps 4 returns 0x226450#64
theorem ms32 : ZerosTo 32 33 0x226450#64 0x226460#64 := by zero_at 32 steps 4 returns 0x226460#64
theorem ms33 : ZerosTo 33 34 0x226460#64 0x226470#64 := by zero_at 33 steps 4 returns 0x226470#64
theorem ms34 : ZerosTo 34 35 0x226470#64 0x226480#64 := by zero_at 34 steps 4 returns 0x226480#64
theorem ms35 : ZerosTo 35 36 0x226480#64 0x226490#64 := by zero_at 35 steps 4 returns 0x226490#64
theorem ms36 : ZerosTo 36 37 0x226490#64 0x2264a0#64 := by zero_at 36 steps 4 returns 0x2264a0#64
theorem ms37 : ZerosTo 37 38 0x2264a0#64 0x2264b0#64 := by zero_at 37 steps 4 returns 0x2264b0#64
theorem ms38 : ZerosTo 38 39 0x2264b0#64 0x2264c0#64 := by zero_at 38 steps 4 returns 0x2264c0#64
theorem ms39 : ZerosTo 39 40 0x2264c0#64 0x2264d0#64 := by zero_at 39 steps 4 returns 0x2264d0#64
theorem ms40 : ZerosTo 40 41 0x2264d0#64 0x2264e0#64 := by zero_at 40 steps 4 returns 0x2264e0#64
theorem ms41 : ZerosTo 41 42 0x2264e0#64 0x2264f0#64 := by zero_at 41 steps 4 returns 0x2264f0#64
theorem ms42 : ZerosTo 42 43 0x2264f0#64 0x226500#64 := by zero_at 42 steps 4 returns 0x226500#64
theorem ms43 : ZerosTo 43 44 0x226500#64 0x226510#64 := by zero_at 43 steps 4 returns 0x226510#64
theorem ms44 : ZerosTo 44 45 0x226510#64 0x226520#64 := by zero_at 44 steps 4 returns 0x226520#64
theorem ms45 : ZerosTo 45 46 0x226520#64 0x226530#64 := by zero_at 45 steps 4 returns 0x226530#64
theorem ms46 : ZerosTo 46 47 0x226530#64 0x226540#64 := by zero_at 46 steps 4 returns 0x226540#64
theorem ms47 : ZerosTo 47 48 0x226540#64 0x226550#64 := by zero_at 47 steps 4 returns 0x226550#64
theorem ms48 : ZerosTo 48 49 0x226550#64 0x226560#64 := by zero_at 48 steps 4 returns 0x226560#64
theorem ms49 : ZerosTo 49 50 0x226560#64 0x226570#64 := by zero_at 49 steps 4 returns 0x226570#64
theorem ms50 : ZerosTo 50 51 0x226570#64 0x226580#64 := by zero_at 50 steps 4 returns 0x226580#64
theorem ms51 : ZerosTo 51 52 0x226580#64 0x226590#64 := by zero_at 51 steps 4 returns 0x226590#64
theorem ms52 : ZerosTo 52 53 0x226590#64 0x2265a0#64 := by zero_at 52 steps 4 returns 0x2265a0#64
theorem ms53 : ZerosTo 53 54 0x2265a0#64 0x2265b0#64 := by zero_at 53 steps 4 returns 0x2265b0#64
theorem ms54 : ZerosTo 54 55 0x2265b0#64 0x2265c0#64 := by zero_at 54 steps 4 returns 0x2265c0#64
theorem ms55 : ZerosTo 55 56 0x2265c0#64 0x2265d0#64 := by zero_at 55 steps 4 returns 0x2265d0#64
theorem ms56 : ZerosTo 56 57 0x2265d0#64 0x2265e0#64 := by zero_at 56 steps 4 returns 0x2265e0#64
theorem ms57 : ZerosTo 57 58 0x2265e0#64 0x2265f0#64 := by zero_at 57 steps 4 returns 0x2265f0#64
theorem ms58 : ZerosTo 58 59 0x2265f0#64 0x226600#64 := by zero_at 58 steps 4 returns 0x226600#64
theorem ms59 : ZerosTo 59 60 0x226600#64 0x226610#64 := by zero_at 59 steps 4 returns 0x226610#64
theorem ms60 : ZerosTo 60 61 0x226610#64 0x226620#64 := by zero_at 60 steps 4 returns 0x226620#64
theorem ms61 : ZerosTo 61 62 0x226620#64 0x226630#64 := by zero_at 61 steps 4 returns 0x226630#64
theorem ms62 : ZerosTo 62 63 0x226630#64 0x226640#64 := by zero_at 62 steps 4 returns 0x226640#64
theorem ms63 : ZerosTo 63 64 0x226640#64 0x226650#64 := by zero_at 63 steps 4 returns 0x226650#64
theorem ms64 : ZerosTo 64 65 0x226650#64 0x226660#64 := by zero_at 64 steps 4 returns 0x226660#64
theorem ms65 : ZerosTo 65 66 0x226660#64 0x226674#64 := by zero_at 65 steps 5 returns 0x226674#64
theorem ms66 : ZerosTo 66 67 0x226674#64 0x226688#64 := by zero_at 66 steps 5 returns 0x226688#64

theorem msAll : ZerosTo 2 67 0x226270#64 0x226688#64 :=
  ms2.trans (ms3.trans (ms4.trans (ms5.trans (ms6.trans (ms7.trans (ms8.trans (ms9.trans (
    ms10.trans (ms11.trans (ms12.trans (ms13.trans (ms14.trans (ms15.trans (ms16.trans (ms17.trans (
    ms18.trans (ms19.trans (ms20.trans (ms21.trans (ms22.trans (ms23.trans (ms24.trans (ms25.trans (
    ms26.trans (ms27.trans (ms28.trans (ms29.trans (ms30.trans (ms31.trans (ms32.trans (ms33.trans (
    ms34.trans (ms35.trans (ms36.trans (ms37.trans (ms38.trans (ms39.trans (ms40.trans (ms41.trans (
    ms42.trans (ms43.trans (ms44.trans (ms45.trans (ms46.trans (ms47.trans (ms48.trans (ms49.trans (
    ms50.trans (ms51.trans (ms52.trans (ms53.trans (ms54.trans (ms55.trans (ms56.trans (ms57.trans (
    ms58.trans (ms59.trans (ms60.trans (ms61.trans (ms62.trans (ms63.trans (ms64.trans (ms65.trans (ms66))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Harness.Sha2.SkBlocks32
