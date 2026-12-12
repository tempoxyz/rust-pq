/-
SHAKE-128s/f signing: the harness dispatch, public API wrapper and stdout path.
The underlying signer and context builder run on the same text as these steps.
-/
import Harness.Main.Entry
import Harness.Main.Steps
open Arm64 ProofLib ProofLib.ProgramReflection ProofLib.GenDecodes KeccakBin.Round

namespace Harness.Main.Sign

gen_concrete_fetches hmainS Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0x418, 0x464), (0x2f8, 0x344), (0x528, 0x538), (0x212f8, 0x21330), (0x212bc, 0x212f4), (0x1f678, 0x1f678)]

def sdispatchSWords : List (BitVec 32) :=
  [0x7100051f#32, 0x54002581#32, 0xf101053f#32, 0x54002749#32, 0xd1014928#32, 0xb100411f#32,
   0x54002762#32, 0xb40027c8#32, 0xb0008188#32, 0x395a4903#32, 0xd1014d28#32, 0xeb030102#32,
   0x540027a3#32, 0x8b030148#32, 0x910003e0#32, 0x91014d01#32, 0x940083a8#32, 0xf94003e8#32,
   0xb100051f#32, 0x54000621#32]

theorem sdispatchS_hasCode : Harness.Text.mainProg.hasCode 0x2131f8#64 sdispatchSWords :=
  Harness.Text.mainProg_hasWords 262 20 _ rfl (by decide +kernel)

def sdispatchFWords : List (BitVec 32) :=
  [0x7100051f#32, 0x540025e1#32, 0xf101053f#32, 0x54002689#32, 0xd1014928#32, 0xb100411f#32,
   0x540026a2#32, 0xb4002708#32, 0xb0008188#32, 0x395a4903#32, 0xd1014d28#32, 0xeb030102#32,
   0x540026e3#32, 0x8b030148#32, 0x910003e0#32, 0x91014d01#32, 0x940083e1#32, 0xf94003e8#32,
   0xb100051f#32, 0x54000f21#32]

theorem sdispatchF_hasCode : Harness.Text.mainProg.hasCode 0x2130d8#64 sdispatchFWords :=
  Harness.Text.mainProg_hasWords 190 20 _ rfl (by decide +kernel)

def swriteWords : List (BitVec 32) :=
  [0xa94087e0#32, 0x9400038d#32, 0xaa1f03e0#32, 0x52800bc8#32, 0xd4000001#32]

theorem swrite_hasCode : Harness.Text.mainProg.hasCode 0x213308#64 swriteWords :=
  Harness.Text.mainProg_hasWords 330 5 _ rfl (by decide +kernel)

def sapiSWords : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911a4c63#32,
   0x910023e0#32, 0x97fff8dc#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e629c1#32, 0x9100c3ff#32, 0x17fff8d2#32]

theorem sapiS_hasCode : Harness.Text.mainProg.hasCode 0x2340d8#64 sapiSWords :=
  Harness.Text.mainProg_hasWords 33982 15 _ rfl (by decide +kernel)

def sapiFWords : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911a4c63#32,
   0x910023e0#32, 0x97fff8eb#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e62a61#32, 0x9100c3ff#32, 0x17fff8e1#32]

theorem sapiF_hasCode : Harness.Text.mainProg.hasCode 0x23409c#64 sapiFWords :=
  Harness.Text.mainProg_hasWords 33967 15 _ rfl (by decide +kernel)

def stailWords : List (BitVec 32) :=
  [0x17ffdf24#32]

theorem stail_hasCode : Harness.Text.mainProg.hasCode 0x232458#64 stailWords :=
  Harness.Text.mainProg_hasWords 32158 1 _ rfl (by decide +kernel)


arm64_proof_prelude

abbrev setId (f : Bool) : BitVec 8 := if f then 7#8 else 6#8
abbrev table (f : Bool) : BitVec 64 := if f then 0x2001ac#64 else 0x2001a8#64
abbrev jump (f : Bool) : BitVec 32 := if f then 0x264#32 else 0x384#32
abbrev apiEntry (f : Bool) : BitVec 64 := if f then 0x23409c#64 else 0x2340d8#64
abbrev afterWC (f : Bool) : BitVec 64 := if f then 0x2340bc#64 else 0x2340f8#64
abbrev afterSign (f : Bool) : BitVec 64 := if f then 0x21311c#64 else 0x21323c#64
abbrev paramAddr (f : Bool) : BitVec 64 := if f then 0x200618#64 else 0x200640#64

abbrev Header (f : Bool) (cl : BitVec 8) : SepProp :=
  (0x1244640#64 ↦₈ 1#8) ∗ (0x1244641#64 ↦₈ setId f) ∗ (table f ↦₃₂ᵣ jump f) ∗
  (0x1244692#64 ↦₈ cl)

set_option maxHeartbeats 16000000 in
theorem dispatch (f : Bool) (s : State) (cl : BitVec 8) (L : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L) (hx10 : s.readReg64 (.gpr 10#5) = 0x1244640#64)
    (hL1 : 83 + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = apiEntry f → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp →
      s1.readReg64 (.gpr 1#5) = 0x1244693#64 + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - 83#64 - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = afterSign f → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1 (Header f cl ∗ F) post) :
    SepWP Harness.Text.mainProg target s (Header f cl ∗ F) post := by
  have hcode := entry_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; simp at hL1; omega
  have hb2 : L.ule 65#64 = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega
  have hb3 : (18446744073709551600#64).ule (L - 82#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hb4 : ¬ (L - 82#64 = 0#64) := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - 83#64) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  have hs := sdispatchS_hasCode
  have hf := sdispatchF_hasCode
  cases f <;> simp only [Header, table, jump, setId, apiEntry, afterSign, Bool.false_eq_true,
    ite_false, ite_true, sepConj_assoc] at hnext ⊢ <;> (
    wp_sym_steps 3
    wp_sym_steps 9
    wp_sym_step
    wp_sym_steps 40
    wp_sym_step
    wp_sym_steps 40
    wp_sym_step
    wp_sym_steps 40
    wp_sym_step
    wp_sym_steps 4
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]
    all_goals bv_omega)

set_option maxHeartbeats 16000000 in
theorem apiHead (f : Bool) (s : State) (pm ml cl : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = apiEntry f) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp) (hx1 : s.readReg64 (.gpr 1#5) = pm)
    (hx2 : s.readReg64 (.gpr 2#5) = ml) (hx3 : s.readReg64 (.gpr 3#5) = cl)
    (hx30 : s.readReg64 (.gpr 30#5) = afterSign f)
    (hnext : ∀ s1 : State, s1.pc = 0x232464#64 → s1.status = .Running → s1.sp = s.sp - 48#64 →
      s1.readReg64 (.gpr 0#5) = s1.sp + 8#64 → s1.readReg64 (.gpr 1#5) = pm →
      s1.readReg64 (.gpr 2#5) = ml → s1.readReg64 (.gpr 3#5) = 0x1244693#64 →
      s1.readReg64 (.gpr 4#5) = cl → s1.readReg64 (.gpr 19#5) = s.sp →
      s1.readReg64 (.gpr 30#5) = afterWC f → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s1.sp + 32#64) ↦₆₄ afterSign f) ∗ ((s1.sp + 40#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (memRegion (s.sp - 48#64 + 32#64) 8 ∗ memRegion (s.sp - 48#64 + 40#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun v => SepWP.exists_elim fun w => ?_
  have hs := sapiS_hasCode
  have hf := sapiF_hasCode
  cases f <;> simp only [apiEntry, afterSign, afterWC, Bool.false_eq_true, ite_false, ite_true]
      at hpc hx30 hnext <;> (
    wp_sym_steps 8
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun, hx1, hx2])

set_option maxHeartbeats 16000000 in
theorem apiTail (f : Bool) (s : State) (pm ml saved : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = afterWC f) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 48#64)
    (hnext : ∀ s1 : State, s1.pc = 0x22a0e8#64 → s1.status = .Running → s1.sp = s.sp + 48#64 →
      s1.readReg64 (.gpr 0#5) = s1.sp → s1.readReg64 (.gpr 1#5) = paramAddr f →
      s1.readReg64 (.gpr 2#5) = pm → s1.readReg64 (.gpr 3#5) = ml →
      s1.readReg64 (.gpr 30#5) = afterSign f → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp + 16#64) ↦₆₄ pm) ∗ ((s.sp + 24#64) ↦₆₄ ml) ∗
          ((s.sp + 32#64) ↦₆₄ afterSign f) ∗ ((s.sp + 40#64) ↦₆₄ saved) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp + 16#64) ↦₆₄ pm) ∗ ((s.sp + 24#64) ↦₆₄ ml) ∗
        ((s.sp + 32#64) ↦₆₄ afterSign f) ∗ ((s.sp + 40#64) ↦₆₄ saved) ∗ F) post := by
  have hs := sapiS_hasCode
  have hf := sapiF_hasCode
  have ht := stail_hasCode
  cases f <;> simp only [afterWC, afterSign, paramAddr, Bool.false_eq_true, ite_false, ite_true]
      at hpc hnext ⊢ <;> (
    wp_sym_steps 7
    wp_sym_step
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun])

set_option maxHeartbeats 16000000 in
theorem writeAll (cnt : BitVec 64) (hc : 0 < cnt.toNat) (hsmall : cnt.toNat < 65536) (s : State) (buf : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = cnt.toNat)
    (hva : buf.toNat + cnt.toNat ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214140#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = buf) (hx1 : s.readReg64 (.gpr 1#5) = cnt)
    (hnext : ∀ s1 : State, s1.pc = s.readReg64 .lr → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout bs →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 16#64) ↦₆₄ s.readReg64 .lr) ∗ (buf ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.mainProg target s (memRegion (s.sp - 16#64) 8 ∗ (buf ↦ₛ bs) ∗ F) post := by
  rw [memRegion_eight]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun v => ?_
  have hcode := wall_hasCode
  have nz : ¬cnt = 0#64 := by intro h; rw [h] at hc; simp at hc
  have hz : (cnt == 0#64) = false := by simpa using nz
  · wp_sym_steps 6
    rw [sepConj_left_comm]
    apply SepWP.step_svc_write_stdio true (pc := 0x214158#64) (buf := buf) (count := cnt)
      (hmax := by unfold Arm64.MAX_RW_COUNT; omega) (hva := hva)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · exact Program.fetch_of_hasCode_decodeAt 6 hcode (by rfl) (by rfl)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · exact hlen
    · rw [Program.evalInst_svc0]
      show evalSvc Syscall.standard _ = _
      rw [evalSvc_standard]
      exact execSyscall_write _ (by simp [wp_norm, arm64_norm])
    try simp only [ite_true, BitVec.reduceAdd]
    rw [sepConj_left_comm]
    wp_sym_steps 9
    refine hnext _ ?_ ?_ ?_ ?_
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, State.appendTrace]

set_option maxHeartbeats 16000000 in
theorem emit (f : Bool) (s : State) (cap ptr : BitVec 64) (sig : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = afterSign f) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hcap : cap.toNat < 2 ^ 63) (hpos : 0 < sig.length) (hsmall : sig.length < 65536)
    (hva : ptr.toNat + sig.length ≤ Arm64.USER_VA_LIMIT)
    (hnext : ∀ sf : State, sf.pc = 0x213318#64 → sf.status = .Running →
      sf.readReg64 (.gpr 0#5) = 0#64 → sf.readReg64 (.gpr 8#5) = 94#64 →
      sf.trace = s.trace ++ TraceEvent.ofBytes .stdout sig →
      ∀ Q, SepWP Harness.Text.mainProg target sf Q post) :
    SepWP Harness.Text.mainProg target s
      ((s.sp ↦₆₄ cap) ∗ ((s.sp + 8#64) ↦₆₄ ptr) ∗
       ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ memRegion (s.sp - 16#64) 8 ∗
       (ptr ↦ₛ sig) ∗ F) post := by
  have hs := sdispatchS_hasCode
  have hf := sdispatchF_hasCode
  have ho := swrite_hasCode
  have hnc : ¬(cap + 1#64 = 0#64) := by bv_omega
  have hnc' : (cap + 1#64 == 0#64) = false := by simpa using hnc
  have hlen : (BitVec.ofNat 64 sig.length).toNat = sig.length := by
    rw [BitVec.toNat_ofNat]; omega
  cases f <;> simp only [afterSign, Bool.false_eq_true, ite_false, ite_true] at hpc <;> (
    wp_sym_steps 3
    wp_sym_step
    wp_sym_step
    wp_reframe [memRegion (s.sp - 16#64) 8, ptr ↦ₛ sig]
    rw [sepConj_assoc]
    refine writeAll (BitVec.ofNat 64 sig.length) (by omega) (by omega)
      _ ptr sig hlen.symm (by omega) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    intro sf hpcf hrunf hspf htrf
    simp only [wp_norm, arm64_norm] at hpcf htrf
    wp_sym_steps 2
    refine hnext _ ?_ ?_ ?_ ?_ ?_ _ <;> simp [wp_norm, arm64_norm, hrunf, htrf])

end Harness.Main.Sign
