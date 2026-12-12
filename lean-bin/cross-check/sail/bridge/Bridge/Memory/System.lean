import Bridge.Memory.Single
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Env (st : St) : Prop where
  fp : FPEnv st
  spe : st.regs.get? SPESampleInFlight = some false
  ctl : st.regs.get? SCTLR_EL1 = some (bit 4)
  hcr : st.regs.get? HCR_EL2 = some (bit 31)
  mp2 : st.regs.get? MPAM2_EL2 = some 0#64
  mp3 : st.regs.get? _MPAM3_EL3 = some 0#64
  ps : ∃ ps : ProcState, st.regs.get? PSTATE = some ps ∧ ps.EL = 0#2 ∧ ps.nRW = 0#1 ∧ ps.SP = 0#1

variable {st : St}

theorem Env.core (e : Env st) : Core st := ⟨e.fp.feat,e.spe⟩

theorem Env.withMem (e : Env st) (μ : Bytes) : Env {st with mem := μ} := by
  have f := e.fp
  exact ⟨⟨f.feat, f.scr, f.cp1, f.cp2, f.cp3, f.sv1, f.sv2, f.sv3, f.zv1, f.zv2, f.zv3, f.mx⟩,
    e.spe,e.ctl,e.hcr,e.mp2,e.mp3,e.ps⟩

theorem Env.le64 (e : Env st) : HaveAArch64 () st = .ok true st := by
  simp [HaveAArch64, orM, toBool, bind, EStateM.bind, pure, EStateM.pure, isFeat _ st e.fp.feat,
    fv_aa64el0, fv_aa64el1, fv_aa64el2, fv_aa64el3]

theorem Env.el64 (e : Env st) (el : BitVec 2) (he : el = EL3 ∨ el = EL1) :
    ELUsingAArch32 el st = .ok false st := by
  rcases he with rfl | rfl <;>
    simp [ELUsingAArch32, IsSecureBelowEL3, SCR_GEN_read, e.le64, Mk_SCRType, _get_SCRType_NS,
      _get_SCR_EL3_Type_RW, ELStateUsingAArch32, ELStateUsingAArch32K, HaveAArch32EL, HaveEL,
      HaveSecureEL2Ext, HaveVirtHostExt, __UNKNOWN_boolean, e.fp.scr, e.hcr, hcr_rw,
      EL0, EL1, EL2, EL3, andM, orM, toBool, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get,
      getThe, MonadStateOf.get, EStateM.get, PreSail.sail_assert, isFeat _ st e.fp.feat, fv_sel2,
      fv_vhe, ub, uv, bit, Sail.BitVec.extractLsb] <;> rfl

theorem Env.el3 (e : Env st) : ELUsingAArch32 EL3 st = .ok false st := e.el64 EL3 (.inl rfl)
theorem Env.el1 (e : Env st) : ELUsingAArch32 EL1 st = .ok false st := e.el64 EL1 (.inr rfl)

theorem Env.sctl (e : Env st) : SCTLR_read__1 () st = .ok (bit 4) st := by
  obtain ⟨ps,hps,hel,_,_⟩ := e.ps
  simp [SCTLR_read__1, S1TranslationRegime__1, S1TranslationRegime, SCTLR_read, HaveEL,
    HaveVirtHostExt, andM, toBool, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get, isFeat _ st e.fp.feat, fv_vhe, e.ctl, hps, hel, e.el3,
    EL0, EL1, EL2, uv] <;> rfl

theorem Env.little (e : Env st) (k : AccessType) : BigEndian k st = .ok false st := by
  obtain ⟨ps,hps,hel,hw,_⟩ := e.ps
  have hnv : featureVec[num_of_Feature Feature.FEAT_NV2]! = false := by decide +kernel
  simp [BigEndian, UsingAArch32, HaveNV2Ext, HaveAArch32, e.le64, ub, e.sctl, PreSail.sail_assert,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get, isFeat _ st e.fp.feat, hnv, hps, hel, hw, EL0] <;> rfl

theorem Env.ss (e : Env st) : SecurityStateAtEL 0#2 st = .ok .SS_NonSecure st := by
  have hrme : featureVec[num_of_Feature Feature.FEAT_RME]! = false := by decide +kernel
  simp [SecurityStateAtEL, SailME.run, PreSail.PreSailME.run, SailME.throw, ExceptT.pure, ExceptT.bind, ExceptT.bindCont,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run, Functor.map,
    EStateM.map, HaveRME, show ELUsingAArch32 3#2 st = .ok false st from e.el3, HaveEL, EL0, EL2, EL3, orM, andM, toBool, PreSail.sail_assert,
    bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
    e.fp.scr, isFeat _ st e.fp.feat, hrme, uv] <;> rfl

theorem Env.noMPAM (e : Env st) : MPAMisEnabled () st = .ok false st := by
  simp [MPAMisEnabled, HighestEL, HaveEL, MPAM3_EL3_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, e.mp2, e.mp3] <;> decide +kernel

theorem Env.mpam (e : Env st) (k : AccessType) :
    GenMPAMatEL k 0#2 st = DefaultMPAMinfo .PIdSpace_NonSecure st := by
  have hns : (PARTIDspaceType.PIdSpace_NonSecure == PARTIDspaceType.PIdSpace_NonSecure) = true := by decide
  simp [hns, GenMPAMatEL, SailME.run, PreSail.PreSailME.run, SailME.throw, ExceptT.pure, ExceptT.bind, ExceptT.bindCont,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run, Functor.map,
    EStateM.map, e.ss, PARTIDspaceFromSS, e.noMPAM, andM, toBool, uv, bind, EStateM.bind, pure,
    EStateM.pure] <;> rfl

theorem Env.unaligned (e : Env st) : AlignmentEnforced () st = .ok false st := by
  obtain ⟨ps, hps, hel, _, _⟩ := e.ps
  have hx : (SecurityState.SS_NonSecure == SecurityState.SS_Secure) = false := by decide
  simp [AlignmentEnforced, TranslationRegime, CurrentSecurityState, ELIsInHost, HaveVirtHostExt,
    andM, orM, toBool, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, getThe,
    MonadStateOf.get, EStateM.get, hps, hel, EL0, EL1, EL2, EL3, e.ss, hx,
    show ELUsingAArch32 1#2 st = .ok false st from e.el1, isFeat _ st e.fp.feat,
    fv_vhe, uv, e.ctl] <;> decide +kernel

end Bridge.Mem
