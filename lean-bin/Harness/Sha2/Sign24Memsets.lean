import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg24Specs
import Harness.Sha2.SkBlocks16Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Sha2.SkBlocks16
arm64_proof_prelude

/-- The consecutive 64-byte memset calls preserve the first k zeroed blocks. -/
def ClearRun (i j : Nat) (pc ret : BitVec 64) : Prop :=
  ∀ (hms : MemsetOk) (s : State) (buf : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true → s.readReg64 (.gpr 24#5) = buf →
    (∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → KeepRegs SkBlocks16.KR s t →
      SepWP Harness.Text.textProg target t (Z buf j ∗ F) post) →
    SepWP Harness.Text.textProg target s (Z buf i ∗ F) post

theorem ClearRun.join {i j k : Nat} {a b c : BitVec 64}
    (u : ClearRun i j a b) (v : ClearRun j k b c) : ClearRun i k a c := by
  intro hms s buf F target post hp hr ha x next
  refine u hms s buf F target post hp hr ha x ?_
  intro t tp tr ta ts kt
  refine v hms t buf F target post tp tr ta ((kt.1 24#5 (by decide)).trans x) ?_
  intro w wp wr wa ws kw
  exact next w wp wr wa (ws.trans ts) (kt.trans kw)

set_option hygiene false in
local macro "clear_site_24 " n:num len:num dst:term : tactic => `(tactic| (
  intro hms s buf F target post hp hr ha x24 next
  have hcode := sign24_hasCode
  wp_sym_steps $len
  refine ms_gen hms _ buf $n (by decide) F $dst target post (by simp [wp_norm])
    (by simp [wp_norm,hr]) (by unfold State.spAligned at *; simpa [wp_norm] using ha)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  intro sf p1 r1 a1 ss cs
  refine next sf p1 r1 a1 (by rw [ss];try simp [wp_norm]) ?_
  have h := KeepRegs.of_calleeSaved (rs := SkBlocks16.KR) (by decide) cs
  refine ⟨fun r m => ?_,?_,?_⟩
  · rw [h.1 r m]
    simp only [SkBlocks16.KR,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · rw [h.2.1]; simp [wp_norm]
  · rw [h.2.2]; simp [wp_norm]))

private theorem slot2 : ClearRun 2 3 0x21c198#64 0x21c1a8#64 := by clear_site_24 2 4 0x21c1a8#64
private theorem slot3 : ClearRun 3 4 0x21c1a8#64 0x21c1b8#64 := by clear_site_24 3 4 0x21c1b8#64
private theorem slot4 : ClearRun 4 5 0x21c1b8#64 0x21c1c8#64 := by clear_site_24 4 4 0x21c1c8#64
private theorem slot5 : ClearRun 5 6 0x21c1c8#64 0x21c1d8#64 := by clear_site_24 5 4 0x21c1d8#64
private theorem slot6 : ClearRun 6 7 0x21c1d8#64 0x21c1e8#64 := by clear_site_24 6 4 0x21c1e8#64
private theorem slot7 : ClearRun 7 8 0x21c1e8#64 0x21c1f8#64 := by clear_site_24 7 4 0x21c1f8#64
private theorem slot8 : ClearRun 8 9 0x21c1f8#64 0x21c208#64 := by clear_site_24 8 4 0x21c208#64
private theorem slot9 : ClearRun 9 10 0x21c208#64 0x21c218#64 := by clear_site_24 9 4 0x21c218#64
private theorem slot10 : ClearRun 10 11 0x21c218#64 0x21c228#64 := by clear_site_24 10 4 0x21c228#64
private theorem slot11 : ClearRun 11 12 0x21c228#64 0x21c238#64 := by clear_site_24 11 4 0x21c238#64
private theorem slot12 : ClearRun 12 13 0x21c238#64 0x21c248#64 := by clear_site_24 12 4 0x21c248#64
private theorem slot13 : ClearRun 13 14 0x21c248#64 0x21c258#64 := by clear_site_24 13 4 0x21c258#64
private theorem slot14 : ClearRun 14 15 0x21c258#64 0x21c268#64 := by clear_site_24 14 4 0x21c268#64
private theorem slot15 : ClearRun 15 16 0x21c268#64 0x21c278#64 := by clear_site_24 15 4 0x21c278#64
private theorem slot16 : ClearRun 16 17 0x21c278#64 0x21c288#64 := by clear_site_24 16 4 0x21c288#64
private theorem slot17 : ClearRun 17 18 0x21c288#64 0x21c298#64 := by clear_site_24 17 4 0x21c298#64
private theorem slot18 : ClearRun 18 19 0x21c298#64 0x21c2a8#64 := by clear_site_24 18 4 0x21c2a8#64
private theorem slot19 : ClearRun 19 20 0x21c2a8#64 0x21c2b8#64 := by clear_site_24 19 4 0x21c2b8#64
private theorem slot20 : ClearRun 20 21 0x21c2b8#64 0x21c2c8#64 := by clear_site_24 20 4 0x21c2c8#64
private theorem slot21 : ClearRun 21 22 0x21c2c8#64 0x21c2d8#64 := by clear_site_24 21 4 0x21c2d8#64
private theorem slot22 : ClearRun 22 23 0x21c2d8#64 0x21c2e8#64 := by clear_site_24 22 4 0x21c2e8#64
private theorem slot23 : ClearRun 23 24 0x21c2e8#64 0x21c2f8#64 := by clear_site_24 23 4 0x21c2f8#64
private theorem slot24 : ClearRun 24 25 0x21c2f8#64 0x21c308#64 := by clear_site_24 24 4 0x21c308#64
private theorem slot25 : ClearRun 25 26 0x21c308#64 0x21c318#64 := by clear_site_24 25 4 0x21c318#64
private theorem slot26 : ClearRun 26 27 0x21c318#64 0x21c328#64 := by clear_site_24 26 4 0x21c328#64
private theorem slot27 : ClearRun 27 28 0x21c328#64 0x21c338#64 := by clear_site_24 27 4 0x21c338#64
private theorem slot28 : ClearRun 28 29 0x21c338#64 0x21c348#64 := by clear_site_24 28 4 0x21c348#64
private theorem slot29 : ClearRun 29 30 0x21c348#64 0x21c358#64 := by clear_site_24 29 4 0x21c358#64
private theorem slot30 : ClearRun 30 31 0x21c358#64 0x21c368#64 := by clear_site_24 30 4 0x21c368#64
private theorem slot31 : ClearRun 31 32 0x21c368#64 0x21c378#64 := by clear_site_24 31 4 0x21c378#64
private theorem slot32 : ClearRun 32 33 0x21c378#64 0x21c388#64 := by clear_site_24 32 4 0x21c388#64
private theorem slot33 : ClearRun 33 34 0x21c388#64 0x21c398#64 := by clear_site_24 33 4 0x21c398#64
private theorem slot34 : ClearRun 34 35 0x21c398#64 0x21c3a8#64 := by clear_site_24 34 4 0x21c3a8#64
private theorem slot35 : ClearRun 35 36 0x21c3a8#64 0x21c3b8#64 := by clear_site_24 35 4 0x21c3b8#64
private theorem slot36 : ClearRun 36 37 0x21c3b8#64 0x21c3c8#64 := by clear_site_24 36 4 0x21c3c8#64
private theorem slot37 : ClearRun 37 38 0x21c3c8#64 0x21c3d8#64 := by clear_site_24 37 4 0x21c3d8#64
private theorem slot38 : ClearRun 38 39 0x21c3d8#64 0x21c3e8#64 := by clear_site_24 38 4 0x21c3e8#64
private theorem slot39 : ClearRun 39 40 0x21c3e8#64 0x21c3f8#64 := by clear_site_24 39 4 0x21c3f8#64
private theorem slot40 : ClearRun 40 41 0x21c3f8#64 0x21c408#64 := by clear_site_24 40 4 0x21c408#64
private theorem slot41 : ClearRun 41 42 0x21c408#64 0x21c418#64 := by clear_site_24 41 4 0x21c418#64
private theorem slot42 : ClearRun 42 43 0x21c418#64 0x21c428#64 := by clear_site_24 42 4 0x21c428#64
private theorem slot43 : ClearRun 43 44 0x21c428#64 0x21c438#64 := by clear_site_24 43 4 0x21c438#64
private theorem slot44 : ClearRun 44 45 0x21c438#64 0x21c448#64 := by clear_site_24 44 4 0x21c448#64
private theorem slot45 : ClearRun 45 46 0x21c448#64 0x21c458#64 := by clear_site_24 45 4 0x21c458#64
private theorem slot46 : ClearRun 46 47 0x21c458#64 0x21c468#64 := by clear_site_24 46 4 0x21c468#64
private theorem slot47 : ClearRun 47 48 0x21c468#64 0x21c478#64 := by clear_site_24 47 4 0x21c478#64
private theorem slot48 : ClearRun 48 49 0x21c478#64 0x21c488#64 := by clear_site_24 48 4 0x21c488#64
private theorem slot49 : ClearRun 49 50 0x21c488#64 0x21c498#64 := by clear_site_24 49 4 0x21c498#64
private theorem slot50 : ClearRun 50 51 0x21c498#64 0x21c4a8#64 := by clear_site_24 50 4 0x21c4a8#64
private theorem slot51 : ClearRun 51 52 0x21c4a8#64 0x21c4b8#64 := by clear_site_24 51 4 0x21c4b8#64
private theorem slot52 : ClearRun 52 53 0x21c4b8#64 0x21c4c8#64 := by clear_site_24 52 4 0x21c4c8#64
private theorem slot53 : ClearRun 53 54 0x21c4c8#64 0x21c4d8#64 := by clear_site_24 53 4 0x21c4d8#64
private theorem slot54 : ClearRun 54 55 0x21c4d8#64 0x21c4e8#64 := by clear_site_24 54 4 0x21c4e8#64
private theorem slot55 : ClearRun 55 56 0x21c4e8#64 0x21c4f8#64 := by clear_site_24 55 4 0x21c4f8#64
private theorem slot56 : ClearRun 56 57 0x21c4f8#64 0x21c508#64 := by clear_site_24 56 4 0x21c508#64
private theorem slot57 : ClearRun 57 58 0x21c508#64 0x21c518#64 := by clear_site_24 57 4 0x21c518#64
private theorem slot58 : ClearRun 58 59 0x21c518#64 0x21c528#64 := by clear_site_24 58 4 0x21c528#64
private theorem slot59 : ClearRun 59 60 0x21c528#64 0x21c538#64 := by clear_site_24 59 4 0x21c538#64
private theorem slot60 : ClearRun 60 61 0x21c538#64 0x21c548#64 := by clear_site_24 60 4 0x21c548#64
private theorem slot61 : ClearRun 61 62 0x21c548#64 0x21c558#64 := by clear_site_24 61 4 0x21c558#64
private theorem slot62 : ClearRun 62 63 0x21c558#64 0x21c568#64 := by clear_site_24 62 4 0x21c568#64
private theorem slot63 : ClearRun 63 64 0x21c568#64 0x21c578#64 := by clear_site_24 63 4 0x21c578#64
private theorem slot64 : ClearRun 64 65 0x21c578#64 0x21c588#64 := by clear_site_24 64 4 0x21c588#64
private theorem slot65 : ClearRun 65 66 0x21c588#64 0x21c59c#64 := by clear_site_24 65 5 0x21c59c#64
private theorem slot66 : ClearRun 66 67 0x21c59c#64 0x21c5b0#64 := by clear_site_24 66 5 0x21c5b0#64

theorem slots : ClearRun 2 67 0x21c198#64 0x21c5b0#64 :=
  ((((((slot2.join slot3).join (slot4.join slot5)).join ((slot6.join slot7).join (slot8.join slot9))).join (((slot10.join slot11).join (slot12.join slot13)).join ((slot14.join slot15).join (slot16.join slot17)))).join ((((slot18.join slot19).join (slot20.join slot21)).join ((slot22.join slot23).join (slot24.join slot25))).join (((slot26.join slot27).join (slot28.join slot29)).join ((slot30.join slot31).join (slot32.join slot33))))).join (((((slot34.join slot35).join (slot36.join slot37)).join ((slot38.join slot39).join (slot40.join slot41))).join (((slot42.join slot43).join (slot44.join slot45)).join ((slot46.join slot47).join (slot48.join slot49)))).join ((((slot50.join slot51).join (slot52.join slot53)).join ((slot54.join slot55).join (slot56.join slot57))).join (((slot58.join slot59).join (slot60.join slot61)).join ((slot62.join slot63).join (slot64.join (slot65.join slot66)))))))

end Harness.Sha2.Sign24
