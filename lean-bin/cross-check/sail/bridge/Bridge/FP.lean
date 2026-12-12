import Bridge.Branch
import Init.Internal.Order.While
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge
open Lean.Order

/-- The pointwise flat order permits a single unfolding of a Sail while-loop.
The bottom result is never reached on the terminating paths below. -/
local instance : MonadTail SailM where
  instCCPO β := inferInstanceAs (CCPO (St → FlatOrder
    (b := (EStateM.Result.error (.Unreachable : Sail.Error exception) (default : St) :
      EStateM.Result (Sail.Error exception) St β))))
  bind_mono_right {_ _ a f₁ f₂} _ h := by
    intro st
    change FlatOrder.rel (EStateM.bind a f₁ st) (EStateM.bind a f₂ st)
    simp only [EStateM.bind]
    cases a st with
    | error e t => exact FlatOrder.rel.refl
    | ok x t => exact h x t


set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem f2048 : FloorPow2 2048 = pure 2048 := by
  simp (config := {decide := true}) [FloorPow2, PreSail.sail_assert, forIn]
  iterate 12 (rw [Lean.Loop.forIn_eq_of_monadTail]; simp (config := {decide := true}))
  rfl

theorem f2047 : FloorPow2 2047 = pure 1024 := by
  simp (config := {decide := true}) [FloorPow2, PreSail.sail_assert, forIn]
  iterate 11 (rw [Lean.Loop.forIn_eq_of_monadTail]; simp (config := {decide := true}))
  rfl

theorem pow2 : IsPow2 2048 = pure true := by
  simp [IsPow2, CeilPow2, f2048, f2047]

theorem implSVE : ImplementedSVEVectorLength 128 = pure 128 := by
  simp (config := {decide := true}) [ImplementedSVEVectorLength, MaxImplementedVL, Functions.MAX_VL, toBool, pow2,
    Align_int, fdiv_int, PreSail.sail_assert, andM, forIn, liftM]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp (config := {decide := true})
  rfl

theorem read_max {α : Type} (st : St)
    (mx : st.regs.get? __max_implemented_smeveclen = some 512)
    (k : Int → SailME α α) :
    SailME.run (do let x ← MaxImplementedSVL (); k x) st = SailME.run (k 512) st := by
  simp [SailME.run, PreSail.PreSailME.run, MaxImplementedSVL, bind, ExceptT.bind, ExceptT.bindCont,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.run, Functor.map, EStateM.map,
    EStateM.bind, PreSail.readReg, getThe, get, MonadStateOf.get, EStateM.get, mx]
  rfl

theorem implSME (st : St) (mx : st.regs.get? __max_implemented_smeveclen = some 512) :
    ImplementedSMEVectorLength 128 st = .ok 128 st := by
  unfold ImplementedSMEVectorLength
  rw [read_max st mx]
  simp (config := {decide := true}) [SupportedPowerTwoSVL, PreSail.sail_assert, Align_int,
    fdiv_int, forIn, liftM]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp (config := {decide := true})
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp (config := {decide := true})
  rfl

structure FPEnv (st : St) : Prop where
  feat : st.regs.get? FeatureImpl = some featureVec
  scr  : st.regs.get? SCR_EL3 = some (bit 0 ||| bit 10)
  cp1  : st.regs.get? CPACR_EL1 = some (bit 20 ||| bit 21)
  cp2  : st.regs.get? CPTR_EL2 = some 0#64
  cp3  : st.regs.get? CPTR_EL3 = some 0#64
  sv1  : st.regs.get? SMCR_EL1 = some 0#64
  sv2  : st.regs.get? SMCR_EL2 = some 0#64
  sv3  : st.regs.get? SMCR_EL3 = some 0#64
  zv1  : st.regs.get? ZCR_EL1 = some 0#64
  zv2  : st.regs.get? ZCR_EL2 = some 0#64
  zv3  : st.regs.get? ZCR_EL3 = some 0#64
  mx   : st.regs.get? __max_implemented_smeveclen = some 512

theorem fv_sme : featureVec[num_of_Feature Feature.FEAT_SME]! = false := by decide +kernel
theorem fv_sve : featureVec[num_of_Feature Feature.FEAT_SVE]! = false := by decide +kernel

theorem checkFP (st : St) (ps : ProcState) (env : FPEnv st)
    (hps : st.regs.get? PSTATE = some ps) (hel : ps.EL = 0#2) :
    CheckFPAdvSIMDEnabled64 () st = .ok () st := by
  obtain ⟨hf, hs, hc1, hc2, hc3, _⟩ := env
  simp [CheckFPAdvSIMDEnabled64, AArch64_CheckFPAdvSIMDEnabled, AArch64_CheckFPEnabled,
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

theorem vl (st : St) (ps : ProcState) (env : FPEnv st)
    (hps : st.regs.get? PSTATE = some ps) (hel : ps.EL = 0#2) :
    CurrentVL_read () st = .ok 128 st := by
  obtain ⟨hf, hs, hc1, hc2, hc3, sv1, sv2, sv3, zv1, zv2, zv3, mx⟩ := env
  simp [CurrentVL_read, CurrentNSVL_read, CurrentSVL_read, HaveSVE, IsInHost, ELIsInHost,
    _get_ZCR_EL1_Type_LEN, _get_ZCR_EL2_Type_LEN, _get_ZCR_EL3_Type_LEN,
    _get_SMCR_EL1_Type_LEN, _get_SMCR_EL2_Type_LEN, _get_SMCR_EL3_Type_LEN,
    undefined_int, PreSail.undefined_int, sv1, sv2, sv3, zv1, zv2, zv3, mx, HaveSME, HaveVirtHostExt, HaveEL,
    SCR_GEN_read, EL2Enabled, HaveSecureEL2Ext, IsSecureEL2Enabled, IsFeatureImplemented,
    _get_CPTR_EL2_Type_TFP, _get_CPTR_EL3_Type_TFP, _get_CPACR_EL1_Type_FPEN,
    bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get, EStateM.get,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, toBool,
    andM, orM, PreSail.sail_assert, hps, hel, hf, hs, hc1, hc2, hc3, scr_ns, scr_rw, scr_eel2, fv_vhe,
    fv_sme, fv_sel2, EL0, EL1, EL2, EL3, PreSail.choose, undefined_bool, PreSail.undefined_bool,
    undefined_bitvector, PreSail.undefined_bitvector, HaveAArch64, fv_aa64el0,
    fv_aa64el1, fv_aa64el2, fv_aa64el3, trivialChoiceSource, Sail.BitVec.extractLsb, bit, _get_SCRType_NS, Mk_SCRType]
  erw [implSME _ mx]
  simp [EStateM.bind, EStateM.get, EStateM.modifyGet, EStateM.pure, hf, fv_sme, fv_sve, hps,
    hel, hs, sv1, sv2, sv3, zv1, zv2, zv3, fv_vhe, fv_sel2, fv_aa64el0, fv_aa64el1, fv_aa64el2,
    fv_aa64el3, _get_SCRType_NS, Mk_SCRType, bit, Sail.BitVec.extractLsb, implSVE, pure, trivialChoiceSource]
  rfl
end Bridge
