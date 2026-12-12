import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

def Next (s : State) (q : BitVec 64) (ti j r extra : Nat) (bytes : List (BitVec 8)) : Prop :=
  ∃ w0 w1 w2 w3 : BitVec 64, bytes = (asBytes w0 w1 w2 w3) ∧
    Header s (q+32#64) (ti/2) (j+1) (r-1) (extra-1) w0 w1 w2 w3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
theorem next_core (s : State) (q : BitVec 64) (ti j r extra : Nat) (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64)
    (ht : ti < 2^32) (hj : j+2 < 2^32) (hr : 0 < r) (hr32 : r < 2^32) (hE : 0 < extra) (hE32 : extra < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227794#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (cursor : Cursor s q j r extra)
    (next : ∀ t : State, t.pc = (if r = 1 then 0x227974#64 else 0x2277cc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Header t (q+32#64) (ti/2) (j+1) (r-1) (extra-1) (rev64 t0) (rev64 t1) (rev64 t2) (rev64 t3) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 192#64) ↦₃₂ (BitVec.ofNat 32 (ti/2))) ∗
       ((s.sp + 4624#64) ↦ₛ C512.enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 192#64) ↦₃₂ (BitVec.ofNat 32 (ti/2))) ∗
       ((s.sp + 4624#64) ↦ₛ C512.enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨x23, x21, x24, x25⟩ := cursor
  have eq := Harness.Shake.Xpk16.sub1_eq0 r hr hr32
  have hti : (BitVec.ofNat 32 (ti/2)).setWidth 64 = BitVec.ofNat 64 (ti/2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  simp only [C512.enc64,List.flatMap_cons,List.flatMap_nil,List.append_nil,pointsToBytes_append,
    unpack64_length,← pointsTo64_eq_pointsToBytes,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc] at next ⊢
  wp_sym_steps 14
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases b : r = 1 <;> simp [wp_norm,b] <;> (intro e; have := congrArg BitVec.toNat e; simp at this; omega)
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | assumption | rfl | (apply BitVec.eq_of_toNat_eq; simp <;> omega)

theorem update (s : State) (q : BitVec 64) (ti j r extra : Nat)
    (st : List (BitVec 64)) (hs : st.length = 8) (ht : ti < 2^32) (hj : j+2 < 2^32) (hr : 0 < r) (hr32 : r < 2^32) (hE : 0 < extra) (hE32 : extra < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227794#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (cursor : Cursor s q j r extra)
    (next : ∀ t : State, t.pc = (if r = 1 then 0x227974#64 else 0x2277cc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Next t q ti j r extra (truncH st) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 192#64) ↦₃₂ (BitVec.ofNat 32 (ti/2))) ∗
       ((s.sp + 4624#64) ↦ₛ C512.enc64 st) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 192#64) ↦₃₂ (BitVec.ofNat 32 (ti/2))) ∗
       ((s.sp + 4624#64) ↦ₛ C512.enc64 st) ∗ F) post := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7,rfl⟩ : ∃ t0 t1 t2 t3 t4 t5 t6 t7, st = [t0, t1, t2, t3, t4, t5, t6, t7] :=
    match st,hs with
    | [t0, t1, t2, t3, t4, t5, t6, t7],_ => ⟨t0, t1, t2, t3, t4, t5, t6, t7,rfl⟩
  refine next_core s q ti j r extra t0 t1 t2 t3 t4 t5 t6 t7 ht hj hr hr32 hE hE32
    F target post hpc hrun hal cursor ?_
  intro u upc ur ua us uv uh
  exact next u upc ur ua us uv ⟨(rev64 t0), (rev64 t1), (rev64 t2), (rev64 t3), digest .., uh⟩

end Harness.Sha2.Xpk32
