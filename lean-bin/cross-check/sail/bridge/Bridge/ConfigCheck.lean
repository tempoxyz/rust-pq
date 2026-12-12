import Bridge.Sim

open Armv9Bridge.Register
namespace Bridge

/-- Check the system fields required by Cfg, FPEnv and Mem.Env in the
executable instance as well. The tests only change the data registers,
NZCV, PC, and byte memory for each sample. -/
def configOk (base : St) : Bool :=
  base.regs.get? FeatureImpl == some featureVec &&
    base.regs.get? SCR_EL3 == some (bit 0 ||| bit 10) &&
    base.regs.get? TCR_EL1 == some 0#64 &&
    base.regs.get? CPACR_EL1 == some (bit 20 ||| bit 21) &&
    base.regs.get? CPTR_EL2 == some 0#64 &&
    base.regs.get? CPTR_EL3 == some 0#64 &&
    base.regs.get? SMCR_EL1 == some 0#64 &&
    base.regs.get? SMCR_EL2 == some 0#64 &&
    base.regs.get? SMCR_EL3 == some 0#64 &&
    base.regs.get? ZCR_EL1 == some 0#64 &&
    base.regs.get? ZCR_EL2 == some 0#64 &&
    base.regs.get? ZCR_EL3 == some 0#64 &&
    base.regs.get? __max_implemented_smeveclen == some 512 &&
    base.regs.get? SPESampleInFlight == some false &&
    base.regs.get? HCR_EL2 == some (bit 31) &&
    base.regs.get? SCTLR_EL1 == some (bit 4) &&
    base.regs.get? MPAM2_EL2 == some 0#64 &&
    base.regs.get? _MPAM3_EL3 == some 0#64 &&
    (match base.regs.get? PSTATE with
     | some ps => ps.nRW == 0#1 && ps.EL == 0#2 && ps.SP == 0#1
     | none => false)

end Bridge
