import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg16Specs
import Harness.Sha2.SkBlocks16Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.SkBlocks16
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
local macro "clear_site_16 " n:num len:num dst:term : tactic => `(tactic| (
  intro hms s buf F target post hp hr ha x24 next
  have hcode := sign16_hasCode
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

private theorem slot2 : ClearRun 2 3 0x214600#64 0x214610#64 := by clear_site_16 2 4 0x214610#64
private theorem slot3 : ClearRun 3 4 0x214610#64 0x214620#64 := by clear_site_16 3 4 0x214620#64
private theorem slot4 : ClearRun 4 5 0x214620#64 0x214630#64 := by clear_site_16 4 4 0x214630#64
private theorem slot5 : ClearRun 5 6 0x214630#64 0x214640#64 := by clear_site_16 5 4 0x214640#64
private theorem slot6 : ClearRun 6 7 0x214640#64 0x214650#64 := by clear_site_16 6 4 0x214650#64
private theorem slot7 : ClearRun 7 8 0x214650#64 0x214660#64 := by clear_site_16 7 4 0x214660#64
private theorem slot8 : ClearRun 8 9 0x214660#64 0x214670#64 := by clear_site_16 8 4 0x214670#64
private theorem slot9 : ClearRun 9 10 0x214670#64 0x214680#64 := by clear_site_16 9 4 0x214680#64
private theorem slot10 : ClearRun 10 11 0x214680#64 0x214690#64 := by clear_site_16 10 4 0x214690#64
private theorem slot11 : ClearRun 11 12 0x214690#64 0x2146a0#64 := by clear_site_16 11 4 0x2146a0#64
private theorem slot12 : ClearRun 12 13 0x2146a0#64 0x2146b0#64 := by clear_site_16 12 4 0x2146b0#64
private theorem slot13 : ClearRun 13 14 0x2146b0#64 0x2146c0#64 := by clear_site_16 13 4 0x2146c0#64
private theorem slot14 : ClearRun 14 15 0x2146c0#64 0x2146d0#64 := by clear_site_16 14 4 0x2146d0#64
private theorem slot15 : ClearRun 15 16 0x2146d0#64 0x2146e0#64 := by clear_site_16 15 4 0x2146e0#64
private theorem slot16 : ClearRun 16 17 0x2146e0#64 0x2146f0#64 := by clear_site_16 16 4 0x2146f0#64
private theorem slot17 : ClearRun 17 18 0x2146f0#64 0x214700#64 := by clear_site_16 17 4 0x214700#64
private theorem slot18 : ClearRun 18 19 0x214700#64 0x214710#64 := by clear_site_16 18 4 0x214710#64
private theorem slot19 : ClearRun 19 20 0x214710#64 0x214720#64 := by clear_site_16 19 4 0x214720#64
private theorem slot20 : ClearRun 20 21 0x214720#64 0x214730#64 := by clear_site_16 20 4 0x214730#64
private theorem slot21 : ClearRun 21 22 0x214730#64 0x214740#64 := by clear_site_16 21 4 0x214740#64
private theorem slot22 : ClearRun 22 23 0x214740#64 0x214750#64 := by clear_site_16 22 4 0x214750#64
private theorem slot23 : ClearRun 23 24 0x214750#64 0x214760#64 := by clear_site_16 23 4 0x214760#64
private theorem slot24 : ClearRun 24 25 0x214760#64 0x214770#64 := by clear_site_16 24 4 0x214770#64
private theorem slot25 : ClearRun 25 26 0x214770#64 0x214780#64 := by clear_site_16 25 4 0x214780#64
private theorem slot26 : ClearRun 26 27 0x214780#64 0x214790#64 := by clear_site_16 26 4 0x214790#64
private theorem slot27 : ClearRun 27 28 0x214790#64 0x2147a0#64 := by clear_site_16 27 4 0x2147a0#64
private theorem slot28 : ClearRun 28 29 0x2147a0#64 0x2147b0#64 := by clear_site_16 28 4 0x2147b0#64
private theorem slot29 : ClearRun 29 30 0x2147b0#64 0x2147c0#64 := by clear_site_16 29 4 0x2147c0#64
private theorem slot30 : ClearRun 30 31 0x2147c0#64 0x2147d0#64 := by clear_site_16 30 4 0x2147d0#64
private theorem slot31 : ClearRun 31 32 0x2147d0#64 0x2147e0#64 := by clear_site_16 31 4 0x2147e0#64
private theorem slot32 : ClearRun 32 33 0x2147e0#64 0x2147f0#64 := by clear_site_16 32 4 0x2147f0#64
private theorem slot33 : ClearRun 33 34 0x2147f0#64 0x214800#64 := by clear_site_16 33 4 0x214800#64
private theorem slot34 : ClearRun 34 35 0x214800#64 0x214810#64 := by clear_site_16 34 4 0x214810#64
private theorem slot35 : ClearRun 35 36 0x214810#64 0x214820#64 := by clear_site_16 35 4 0x214820#64
private theorem slot36 : ClearRun 36 37 0x214820#64 0x214830#64 := by clear_site_16 36 4 0x214830#64
private theorem slot37 : ClearRun 37 38 0x214830#64 0x214840#64 := by clear_site_16 37 4 0x214840#64
private theorem slot38 : ClearRun 38 39 0x214840#64 0x214850#64 := by clear_site_16 38 4 0x214850#64
private theorem slot39 : ClearRun 39 40 0x214850#64 0x214860#64 := by clear_site_16 39 4 0x214860#64
private theorem slot40 : ClearRun 40 41 0x214860#64 0x214870#64 := by clear_site_16 40 4 0x214870#64
private theorem slot41 : ClearRun 41 42 0x214870#64 0x214880#64 := by clear_site_16 41 4 0x214880#64
private theorem slot42 : ClearRun 42 43 0x214880#64 0x214890#64 := by clear_site_16 42 4 0x214890#64
private theorem slot43 : ClearRun 43 44 0x214890#64 0x2148a0#64 := by clear_site_16 43 4 0x2148a0#64
private theorem slot44 : ClearRun 44 45 0x2148a0#64 0x2148b0#64 := by clear_site_16 44 4 0x2148b0#64
private theorem slot45 : ClearRun 45 46 0x2148b0#64 0x2148c0#64 := by clear_site_16 45 4 0x2148c0#64
private theorem slot46 : ClearRun 46 47 0x2148c0#64 0x2148d0#64 := by clear_site_16 46 4 0x2148d0#64
private theorem slot47 : ClearRun 47 48 0x2148d0#64 0x2148e0#64 := by clear_site_16 47 4 0x2148e0#64
private theorem slot48 : ClearRun 48 49 0x2148e0#64 0x2148f0#64 := by clear_site_16 48 4 0x2148f0#64
private theorem slot49 : ClearRun 49 50 0x2148f0#64 0x214900#64 := by clear_site_16 49 4 0x214900#64
private theorem slot50 : ClearRun 50 51 0x214900#64 0x214910#64 := by clear_site_16 50 4 0x214910#64
private theorem slot51 : ClearRun 51 52 0x214910#64 0x214920#64 := by clear_site_16 51 4 0x214920#64
private theorem slot52 : ClearRun 52 53 0x214920#64 0x214930#64 := by clear_site_16 52 4 0x214930#64
private theorem slot53 : ClearRun 53 54 0x214930#64 0x214940#64 := by clear_site_16 53 4 0x214940#64
private theorem slot54 : ClearRun 54 55 0x214940#64 0x214950#64 := by clear_site_16 54 4 0x214950#64
private theorem slot55 : ClearRun 55 56 0x214950#64 0x214960#64 := by clear_site_16 55 4 0x214960#64
private theorem slot56 : ClearRun 56 57 0x214960#64 0x214970#64 := by clear_site_16 56 4 0x214970#64
private theorem slot57 : ClearRun 57 58 0x214970#64 0x214980#64 := by clear_site_16 57 4 0x214980#64
private theorem slot58 : ClearRun 58 59 0x214980#64 0x214990#64 := by clear_site_16 58 4 0x214990#64
private theorem slot59 : ClearRun 59 60 0x214990#64 0x2149a0#64 := by clear_site_16 59 4 0x2149a0#64
private theorem slot60 : ClearRun 60 61 0x2149a0#64 0x2149b0#64 := by clear_site_16 60 4 0x2149b0#64
private theorem slot61 : ClearRun 61 62 0x2149b0#64 0x2149c0#64 := by clear_site_16 61 4 0x2149c0#64
private theorem slot62 : ClearRun 62 63 0x2149c0#64 0x2149d0#64 := by clear_site_16 62 4 0x2149d0#64
private theorem slot63 : ClearRun 63 64 0x2149d0#64 0x2149e0#64 := by clear_site_16 63 4 0x2149e0#64
private theorem slot64 : ClearRun 64 65 0x2149e0#64 0x2149f0#64 := by clear_site_16 64 4 0x2149f0#64
private theorem slot65 : ClearRun 65 66 0x2149f0#64 0x214a04#64 := by clear_site_16 65 5 0x214a04#64
private theorem slot66 : ClearRun 66 67 0x214a04#64 0x214a18#64 := by clear_site_16 66 5 0x214a18#64

theorem slots : ClearRun 2 67 0x214600#64 0x214a18#64 :=
  ((((((slot2.join slot3).join (slot4.join slot5)).join ((slot6.join slot7).join (slot8.join slot9))).join (((slot10.join slot11).join (slot12.join slot13)).join ((slot14.join slot15).join (slot16.join slot17)))).join ((((slot18.join slot19).join (slot20.join slot21)).join ((slot22.join slot23).join (slot24.join slot25))).join (((slot26.join slot27).join (slot28.join slot29)).join ((slot30.join slot31).join (slot32.join slot33))))).join (((((slot34.join slot35).join (slot36.join slot37)).join ((slot38.join slot39).join (slot40.join slot41))).join (((slot42.join slot43).join (slot44.join slot45)).join ((slot46.join slot47).join (slot48.join slot49)))).join ((((slot50.join slot51).join (slot52.join slot53)).join ((slot54.join slot55).join (slot56.join slot57))).join (((slot58.join slot59).join (slot60.join slot61)).join ((slot62.join slot63).join (slot64.join (slot65.join slot66)))))))

end Harness.Sha2.Sign16
