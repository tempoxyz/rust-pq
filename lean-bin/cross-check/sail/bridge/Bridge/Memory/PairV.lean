import Bridge.Memory.Simulation
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

private theorem fpEnabled (st : St) (ps : ProcState) (env : FPEnv st)
    (hps : st.regs.get? PSTATE = some ps) (hel : ps.EL = 0#2) :
    CheckFPEnabled64 () st = .ok () st := by
  obtain ⟨hf, hs, hc1, hc2, hc3, _⟩ := env
  simp [CheckFPEnabled64, AArch64_CheckFPEnabled,
    AArch64_CheckFPAdvSIMDTrap, HaveSME, HaveVirtHostExt, HaveEL, IsInHost, ELIsInHost,
    SCR_GEN_read, EL2Enabled, HaveSecureEL2Ext, IsSecureEL2Enabled, IsFeatureImplemented,
    _get_CPTR_EL2_Type_TFP, _get_CPTR_EL3_Type_TFP, _get_CPACR_EL1_Type_FPEN,
    bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get, EStateM.get,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, toBool,
    andM, orM, PreSail.sail_assert, hps, hel, hf, hs, hc1, hc2, hc3, scr_ns, scr_rw, scr_eel2, fv_vhe,
    fv_sme, fv_sel2, EL0, EL1, EL2, EL3, PreSail.choose, undefined_bool, PreSail.undefined_bool,
    undefined_bitvector, PreSail.undefined_bitvector, HaveAArch64, fv_aa64el0,
    fv_aa64el1, fv_aa64el2, fv_aa64el3, trivialChoiceSource, Sail.BitVec.extractLsb, bit, _get_SCRType_NS, Mk_SCRType]
  rfl

theorem Match.fpOk {D : Bytes} {s : S} {st : St} (h : Match D s st) :
    CheckFPEnabled64 () st = .ok () st := by
  obtain ⟨ps, hp, he, _⟩ := h.env.ps
  exact fpEnabled st ps h.env.fp hp he

theorem afterV {st : St} (h : Core st) :
    (do
      if ← readReg SPESampleInFlight then SPESampleSIMDFPLoadStore () else pure () : SailM Unit) st =
      .ok () st := by
  simp [bind, EStateM.bind, spe h, pure, EStateM.pure]

private theorem plus0 (a : W64) : Sail.BitVec.addInt a 0 = a := by simp [Sail.BitVec.addInt]

theorem ldp128 (t u n : Nat) (off : Int) (ht : t < 32) (hu : u < 32) (hn : n = 31)
    (ho : (BitVec.ofInt 64 off).toNat % 16 = 0) :
    Body (.ldp 16 t u n off)
      (execute_aarch64_instrs_memory_pair_simdfp_post_idx 128 .MemOp_LOAD n false
        (BitVec.ofInt 64 off) false false t u (n != 31) false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr (by omega) ha
  let a := XSP s n + BitVec.ofInt 64 off
  have ha1 : a.toNat % 16 = 0 := by unfold a; rw [hn]; exact aligned_addr (s := s) (ha hn) ho
  have ha2 : (a + BitVec.ofNat 64 16).toNat % 16 = 0 := by
    unfold a; rw [w.add 16 (by decide)]; unfold a at ha1; omega
  have hl := read16 m.env (w.take 16 (by decide)) m.mem (n != 31) ha1
  have hr := read16 m.env (w.shift 16 16 (by decide)) m.mem (n != 31) ha2
  let x := read128 s.mem a
  let y := read128 s.mem (a + 16#64)
  obtain ⟨st1,h1,m1⟩ := m.putV t ht x
  obtain ⟨st2,h2,m2⟩ := m1.putV u hu y
  refine ⟨_,_,?_,?_,m2⟩
  · simp only [exec,base_ok ha, show ¬ (16:Nat) = 4 from by decide,
      show ¬ (16:Nat) = 8 from by decide, ↓reduceIte]; rfl
  simp only [execute_aarch64_instrs_memory_pair_simdfp_post_idx, uv, bind, EStateM.bind, m.fpOk,
    pure, EStateM.pure, m.env.simd, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte, plus0]
  erw [hl]
  simp only [EStateM.bind, EStateM.pure]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
  have h1' : V_set t 128 (x.setWidth 128) st = .ok () st1 := by simpa using h1
  have h2' : V_set u 128 (y.setWidth 128) st1 = .ok () st2 := by simpa using h2
  simp (config := {decide := true}) only [PreSail.sail_assert, bind, EStateM.bind, pure, EStateM.pure,
    Nat.reduceBEq, Bool.or_true, ↓reduceIte]
  erw [h1']
  simp only [EStateM.bind]
  erw [h2']
  exact afterV m2.env.core

theorem stp128 (t u n : Nat) (off : Int) (ht : t < 32) (hu : u < 32) (hn : n ≤ 31) :
    Body (.stp 16 t u n off)
      (execute_aarch64_instrs_memory_pair_simdfp_post_idx 128 .MemOp_STORE n false
        (BitVec.ofInt 64 off) false false t u (n != 31) false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr hn ha
  let a := XSP s n + BitVec.ofInt 64 off
  have l := w.take 16 (by decide)
  have r := w.shift 16 16 (by decide)
  have hl := write16 m.env l (n != 31) (s.q t)
  have hr := write16 (m.env.withMem (put16 st.mem a.toNat (s.q t))) r (n != 31) (s.q u)
  have hm := m.write ((m.mem.put16 l (s.q t)).put16 r (s.q u))
  obtain ⟨z,hz,hq⟩ := m.vec
  have vt := readV st z hz t (by omega)
  have vu := readV st z hz u (by omega)
  rw [hq t ht] at vt
  rw [hq u hu] at vu
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, show ¬ (16:Nat) = 4 from by decide,
      show ¬ (16:Nat) = 8 from by decide, ↓reduceIte]
  simp only [execute_aarch64_instrs_memory_pair_simdfp_post_idx, uv, bind, EStateM.bind, m.fpOk,
    pure, EStateM.pure, m.env.simd, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte, plus0, vt, vu,
    PreSail.sail_assert, Nat.reduceBEq, Bool.or_true, pure]
  erw [BitVec.setWidth_eq (s.q t),BitVec.setWidth_eq (s.q u)]
  erw [hl]
  simp only [EStateM.bind, EStateM.pure]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
  exact afterV hm.env.core

end Bridge.Mem
