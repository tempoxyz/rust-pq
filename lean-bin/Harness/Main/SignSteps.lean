import Harness.Main.SignCode
open Arm64 ProofLib KeccakBin.Round

namespace Harness.Main.Sign

arm64_proof_prelude

abbrev Family := _root_.Spec.HashFamily

inductive Form where
  | s128 | f128 | s192 | f192 | s256 | f256

abbrev nbytes (f : Form) : Nat := match f with
  | .s128 => 16
  | .f128 => 16
  | .s192 => 24
  | .f192 => 24
  | .s256 => 32
  | .f256 => 32

abbrev prefixLen (f : Form) : Nat := match f with
  | .s128 => 83
  | .f128 => 83
  | .s192 => 123
  | .f192 => 123
  | .s256 => 163
  | .f256 => 163

abbrev clAddr (f : Form) : BitVec 64 := match f with
  | .s128 => 0x1244692#64
  | .f128 => 0x1244692#64
  | .s192 => 0x12446ba#64
  | .f192 => 0x12446ba#64
  | .s256 => 0x12446e2#64
  | .f256 => 0x12446e2#64

abbrev ctxAddr (f : Form) : BitVec 64 := match f with
  | .s128 => 0x1244693#64
  | .f128 => 0x1244693#64
  | .s192 => 0x12446bb#64
  | .f192 => 0x12446bb#64
  | .s256 => 0x12446e3#64
  | .f256 => 0x12446e3#64

abbrev rndAddr (f : Form) : BitVec 64 := match f with
  | .s128 => 0x1244682#64
  | .f128 => 0x1244682#64
  | .s192 => 0x12446a2#64
  | .f192 => 0x12446a2#64
  | .s256 => 0x12446c2#64
  | .f256 => 0x12446c2#64

abbrev paramAddr (f : Form) : BitVec 64 := match f with
  | .s128 => 0x200640#64
  | .f128 => 0x200618#64
  | .s192 => 0x200690#64
  | .f192 => 0x200668#64
  | .s256 => 0x2006e0#64
  | .f256 => 0x2006b8#64

abbrev setId (g : Family) (f : Form) : BitVec 8 := match f with
  | .s128 => if g = .shake then 6#8 else 0#8
  | .f128 => if g = .shake then 7#8 else 1#8
  | .s192 => if g = .shake then 8#8 else 2#8
  | .f192 => if g = .shake then 9#8 else 3#8
  | .s256 => if g = .shake then 10#8 else 4#8
  | .f256 => if g = .shake then 11#8 else 5#8

abbrev table (g : Family) (f : Form) : BitVec 64 := match f with
  | .s128 => if g = .shake then 0x2001a8#64 else 0x200190#64
  | .f128 => if g = .shake then 0x2001ac#64 else 0x200194#64
  | .s192 => if g = .shake then 0x2001b0#64 else 0x200198#64
  | .f192 => if g = .shake then 0x2001b4#64 else 0x20019c#64
  | .s256 => if g = .shake then 0x2001b8#64 else 0x2001a0#64
  | .f256 => if g = .shake then 0x2001bc#64 else 0x2001a4#64

abbrev jump (g : Family) (f : Form) : BitVec 32 := match f with
  | .s128 => if g = .shake then 0x384#32 else 20#32
  | .f128 => if g = .shake then 0x264#32 else 0x2c4#32
  | .s192 => if g = .shake then 0x444#32 else 0x1a4#32
  | .f192 => if g = .shake then 0x144#32 else 0x204#32
  | .s256 => if g = .shake then 0x3e4#32 else 0xe4#32
  | .f256 => if g = .shake then 0x84#32 else 0x324#32

abbrev apiEntry (g : Family) (f : Form) : BitVec 64 := match f with
  | .s128 => if g = .shake then 0x2340d8#64 else 0x234240#64
  | .f128 => if g = .shake then 0x23409c#64 else 0x234204#64
  | .s192 => if g = .shake then 0x234150#64 else 0x2342b8#64
  | .f192 => if g = .shake then 0x234114#64 else 0x23427c#64
  | .s256 => if g = .shake then 0x2341c8#64 else 0x234330#64
  | .f256 => if g = .shake then 0x23418c#64 else 0x2342f4#64

abbrev afterWC (g : Family) (f : Form) : BitVec 64 := match f with
  | .s128 => if g = .shake then 0x2340f8#64 else 0x234260#64
  | .f128 => if g = .shake then 0x2340bc#64 else 0x234224#64
  | .s192 => if g = .shake then 0x234170#64 else 0x2342d8#64
  | .f192 => if g = .shake then 0x234134#64 else 0x23429c#64
  | .s256 => if g = .shake then 0x2341e8#64 else 0x234350#64
  | .f256 => if g = .shake then 0x2341ac#64 else 0x234314#64

abbrev afterSign (g : Family) (f : Form) : BitVec 64 := match f with
  | .s128 => if g = .shake then 0x21323c#64 else 0x212ecc#64
  | .f128 => if g = .shake then 0x21311c#64 else 0x21317c#64
  | .s192 => if g = .shake then 0x2132fc#64 else 0x21305c#64
  | .f192 => if g = .shake then 0x212ffc#64 else 0x2130bc#64
  | .s256 => if g = .shake then 0x21329c#64 else 0x212f9c#64
  | .f256 => if g = .shake then 0x212f3c#64 else 0x2131dc#64

abbrev coreEntry (g : Family) (f : Form) : BitVec 64 := match f with
  | .s128 => if g = .shake then 0x22a0e8#64 else 0x21434c#64
  | .f128 => if g = .shake then 0x22a0e8#64 else 0x21434c#64
  | .s192 => if g = .shake then 0x22ce3c#64 else 0x21beb8#64
  | .f192 => if g = .shake then 0x22ce3c#64 else 0x21beb8#64
  | .s256 => if g = .shake then 0x22f670#64 else 0x22310c#64
  | .f256 => if g = .shake then 0x22f670#64 else 0x22310c#64

abbrev Header (g : Family) (f : Form) (cl : BitVec 8) : SepProp :=
  (0x1244640#64 ↦₈ 1#8) ∗ (0x1244641#64 ↦₈ setId g f) ∗ (table g f ↦₃₂ᵣ jump g f) ∗
  (clAddr f ↦₈ cl)

set_option maxHeartbeats 160000000 in
theorem dispatch (g : Family) (f : Form) (s : State) (cl : BitVec 8) (L : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = L) (hx10 : s.readReg64 (.gpr 10#5) = 0x1244640#64)
    (hL1 : prefixLen f + cl.toNat ≤ L.toNat) (hL2 : L.toNat < 0x100000)
    (hnext : ∀ s1 : State, s1.pc = apiEntry g f → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp →
      s1.readReg64 (.gpr 1#5) = ctxAddr f + BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 2#5) = L - BitVec.ofNat 64 (prefixLen f) - BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 cl →
      s1.readReg64 (.gpr 30#5) = afterSign g f → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1 (Header g f cl ∗ F) post) :
    SepWP Harness.Text.mainProg target s (Header g f cl ∗ F) post := by
  have hcode := entry_hasCode
  have hb1 : (L == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; cases f <;> simp [prefixLen] at hL1 <;> omega
  have hb2 : L.ule (BitVec.ofNat 64 (4*nbytes f + 1)) = false := by
    cases f <;> simp only [nbytes, prefixLen] at hL1 ⊢ <;> (
      simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; simp; omega)
  have hb3 : (BitVec.ofNat 64 (2^64-nbytes f)).ule (L - BitVec.ofNat 64 (prefixLen f - 1)) = false := by
    cases f <;> simp only [nbytes, prefixLen] at hL1 ⊢ <;> (
      simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)
  have hb4 : ¬ (L - BitVec.ofNat 64 (prefixLen f - 1) = 0#64) := by
    cases f <;> simp only [prefixLen] at hL1 ⊢ <;> (
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at this; simp at this; omega)
  have hb5 : (BitVec.zeroExtend 64 cl).ule (L - BitVec.ofNat 64 (prefixLen f)) = true := by
    cases f <;> simp only [prefixLen] at hL1 ⊢ <;> (
      simp only [BitVec.ule, decide_eq_true_eq]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)
  have hsdispatch0 := sdispatch0_hasCode
  have hsdispatch1 := sdispatch1_hasCode
  have hsdispatch2 := sdispatch2_hasCode
  have hsdispatch3 := sdispatch3_hasCode
  have hsdispatch4 := sdispatch4_hasCode
  have hsdispatch5 := sdispatch5_hasCode
  have hsdispatch6 := sdispatch6_hasCode
  have hsdispatch7 := sdispatch7_hasCode
  have hsdispatch8 := sdispatch8_hasCode
  have hsdispatch9 := sdispatch9_hasCode
  have hsdispatch10 := sdispatch10_hasCode
  have hsdispatch11 := sdispatch11_hasCode
  cases g <;> cases f <;> simp only [Family, reduceCtorEq, prefixLen, nbytes, clAddr, ctxAddr, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Header, table, jump, setId, apiEntry, afterSign,
    ite_false, ite_true, sepConj_assoc] at hL1 hb2 hb3 hb4 hb5 hnext ⊢ <;> (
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

set_option maxHeartbeats 160000000 in
theorem apiHead (g : Family) (f : Form) (s : State) (pm ml cl : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = apiEntry g f) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp) (hx1 : s.readReg64 (.gpr 1#5) = pm)
    (hx2 : s.readReg64 (.gpr 2#5) = ml) (hx3 : s.readReg64 (.gpr 3#5) = cl)
    (hx30 : s.readReg64 (.gpr 30#5) = afterSign g f)
    (hnext : ∀ s1 : State, s1.pc = 0x232464#64 → s1.status = .Running → s1.sp = s.sp - 48#64 →
      s1.readReg64 (.gpr 0#5) = s1.sp + 8#64 → s1.readReg64 (.gpr 1#5) = pm →
      s1.readReg64 (.gpr 2#5) = ml → s1.readReg64 (.gpr 3#5) = ctxAddr f →
      s1.readReg64 (.gpr 4#5) = cl → s1.readReg64 (.gpr 19#5) = s.sp →
      s1.readReg64 (.gpr 30#5) = afterWC g f → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s1.sp + 32#64) ↦₆₄ afterSign g f) ∗ ((s1.sp + 40#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (memRegion (s.sp - 48#64 + 32#64) 8 ∗ memRegion (s.sp - 48#64 + 40#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun v => SepWP.exists_elim fun w => ?_
  have hsapi0 := sapi0_hasCode
  have hsapi1 := sapi1_hasCode
  have hsapi2 := sapi2_hasCode
  have hsapi3 := sapi3_hasCode
  have hsapi4 := sapi4_hasCode
  have hsapi5 := sapi5_hasCode
  have hsapi6 := sapi6_hasCode
  have hsapi7 := sapi7_hasCode
  have hsapi8 := sapi8_hasCode
  have hsapi9 := sapi9_hasCode
  have hsapi10 := sapi10_hasCode
  have hsapi11 := sapi11_hasCode
  cases g <;> cases f <;> simp only [Family, reduceCtorEq, ctxAddr, apiEntry, afterSign, afterWC, ite_false, ite_true]
      at hpc hx30 hnext <;> (
    wp_sym_steps 8
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun, hx1, hx2])

set_option maxHeartbeats 160000000 in
theorem apiTail (g : Family) (f : Form) (s : State) (pm ml saved : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = afterWC g f) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 48#64)
    (hnext : ∀ s1 : State, s1.pc = coreEntry g f → s1.status = .Running → s1.sp = s.sp + 48#64 →
      s1.readReg64 (.gpr 0#5) = s1.sp → s1.readReg64 (.gpr 1#5) = paramAddr f →
      s1.readReg64 (.gpr 2#5) = pm → s1.readReg64 (.gpr 3#5) = ml →
      s1.readReg64 (.gpr 30#5) = afterSign g f → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp + 16#64) ↦₆₄ pm) ∗ ((s.sp + 24#64) ↦₆₄ ml) ∗
          ((s.sp + 32#64) ↦₆₄ afterSign g f) ∗ ((s.sp + 40#64) ↦₆₄ saved) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp + 16#64) ↦₆₄ pm) ∗ ((s.sp + 24#64) ↦₆₄ ml) ∗
        ((s.sp + 32#64) ↦₆₄ afterSign g f) ∗ ((s.sp + 40#64) ↦₆₄ saved) ∗ F) post := by
  have hsapi0 := sapi0_hasCode
  have hsapi1 := sapi1_hasCode
  have hsapi2 := sapi2_hasCode
  have hsapi3 := sapi3_hasCode
  have hsapi4 := sapi4_hasCode
  have hsapi5 := sapi5_hasCode
  have hsapi6 := sapi6_hasCode
  have hsapi7 := sapi7_hasCode
  have hsapi8 := sapi8_hasCode
  have hsapi9 := sapi9_hasCode
  have hsapi10 := sapi10_hasCode
  have hsapi11 := sapi11_hasCode
  have hstail0 := stail0_hasCode
  have hstail1 := stail1_hasCode
  have hstail2 := stail2_hasCode
  have hstail3 := stail3_hasCode
  have hstail4 := stail4_hasCode
  have hstail5 := stail5_hasCode
  cases g <;> cases f <;> simp only [Family, reduceCtorEq, coreEntry, afterWC, afterSign, paramAddr, ite_false, ite_true]
      at hpc hnext ⊢ <;> (
    wp_sym_steps 7
    wp_sym_step
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun])

set_option maxHeartbeats 160000000 in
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

set_option maxHeartbeats 160000000 in
theorem emit (g : Family) (f : Form) (s : State) (cap ptr : BitVec 64) (sig : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = afterSign g f) (hrun : s.status = .Running) (hal : s.spAligned = true)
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
  have hsdispatch0 := sdispatch0_hasCode
  have hsdispatch1 := sdispatch1_hasCode
  have hsdispatch2 := sdispatch2_hasCode
  have hsdispatch3 := sdispatch3_hasCode
  have hsdispatch4 := sdispatch4_hasCode
  have hsdispatch5 := sdispatch5_hasCode
  have hsdispatch6 := sdispatch6_hasCode
  have hsdispatch7 := sdispatch7_hasCode
  have hsdispatch8 := sdispatch8_hasCode
  have hsdispatch9 := sdispatch9_hasCode
  have hsdispatch10 := sdispatch10_hasCode
  have hsdispatch11 := sdispatch11_hasCode
  have ho := swrite_hasCode
  have hnc : ¬(cap + 1#64 = 0#64) := by bv_omega
  have hnc' : (cap + 1#64 == 0#64) = false := by simpa using hnc
  have hlen : (BitVec.ofNat 64 sig.length).toNat = sig.length := by
    rw [BitVec.toNat_ofNat]; omega
  cases g <;> cases f <;> simp only [Family, reduceCtorEq, afterSign, ite_false, ite_true] at hpc <;> (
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
