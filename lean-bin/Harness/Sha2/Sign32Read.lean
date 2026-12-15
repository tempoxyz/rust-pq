import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Core
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy32Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Sha2.Vfy32 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
/-- What the loop at `0x223248` leaves alone. -/
abbrev K_dt : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 10#5, 11#5, 15#5, 16#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- One pass of the loop at `0x223248`: the next byte into the accumulator `x9`. -/
theorem dt_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223248#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxp : s.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 i)
    (hxc : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c)
    (hxa : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x223258#64 else 0x223248#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegs K_dt s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := sign32_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [orr64 _ acc hacc, sub1 c hc, Shake.Vfy16.bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, Shake.WDig.add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [K_dt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The loop at `0x223248` with `c` bytes left: `x9` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem dt (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x223248#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x223258#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 9#5) =
        BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take (j + c)) % 2 ^ 64) →
      KeepRegs K_dt s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  induction c with
  | zero => intro j s F target post h; omega
  | succ c ih =>
    intro j s F target post _ hL hc64 hpc hrun hal hxp hxc hxa hnext
    refine dt_body s base bytes (st + j) (c + 1) _ (by omega) (by omega) hc64
      (Nat.mod_lt _ (by decide)) F target post hpc hrun hal hxp hxc hxa ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h11 h12 h10 hk1
    rw [Shake.Vfy16.acc_step bytes st j (by omega)] at h10
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at hpc1
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h10 hk1
    · rw [if_neg (by omega)] at hpc1
      refine ih (j + 1) s1 F target post (by omega) (by omega) (by omega) hpc1 hrun1 hal1
        (by rw [h11]; congr 2) (by rw [h12]; rfl) h10 ?_
      intro s' hpc' hrun' hal' hsp' h10' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
        (by rw [h10', show j + 1 + c = j + (c + 1) by omega]) (hk1.trans hk')

/-- What the loop at `0x223278` leaves alone. -/
abbrev K_dl : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 14#5, 15#5, 16#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- One pass of the loop at `0x223278`: the next byte into the accumulator `x11`. -/
theorem dl_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223278#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxp : s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 i)
    (hxc : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c)
    (hxa : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x223288#64 else 0x223278#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegs K_dl s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := sign32_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [orr64 _ acc hacc, sub1 c hc, Shake.Vfy16.bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, Shake.WDig.add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [K_dl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The loop at `0x223278` with `c` bytes left: `x11` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem dl (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x223278#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x223288#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 11#5) =
        BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take (j + c)) % 2 ^ 64) →
      KeepRegs K_dl s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  induction c with
  | zero => intro j s F target post h; omega
  | succ c ih =>
    intro j s F target post _ hL hc64 hpc hrun hal hxp hxc hxa hnext
    refine dl_body s base bytes (st + j) (c + 1) _ (by omega) (by omega) hc64
      (Nat.mod_lt _ (by decide)) F target post hpc hrun hal hxp hxc hxa ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h11 h12 h10 hk1
    rw [Shake.Vfy16.acc_step bytes st j (by omega)] at h10
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at hpc1
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h10 hk1
    · rw [if_neg (by omega)] at hpc1
      refine ih (j + 1) s1 F target post (by omega) (by omega) (by omega) hpc1 hrun1 hal1
        (by rw [h11]; congr 2) (by rw [h12]; rfl) h10 ?_
      intro s' hpc' hrun' hal' hsp' h10' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
        (by rw [h10', show j + 1 + c = j + (c + 1) by omega]) (hk1.trans hk')

end Harness.Sha2.Sign32
