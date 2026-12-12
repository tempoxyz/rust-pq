import Bridge.Memory.System
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Non-temporal, exclusive, atomic, RCW and LS64 accesses do not occur. -/
def fresh (k : AccessType) : AccessDescriptor :=
  { (default : AccessDescriptor) with
    acctype := k, el := 0#2, ss := .SS_NonSecure,
    mpam := ⟨.PIdSpace_NonSecure, DefaultPARTID, DefaultPMG⟩ }

def desc (k : AccessType) (op : MemOp) (tag : Bool) : AccessDescriptor :=
  {fresh k with pan := true, tagchecked := tag, read := op == .MemOp_LOAD, write := op == .MemOp_STORE}

variable {st : St} {a : W64}

theorem Env.new (e : Env st) (k : AccessType) : NewAccDesc k st = .ok (fresh k) st := by
  obtain ⟨ps,hps,hel,_,_⟩ := e.ps
  have hv : undefined_AccessDescriptor () st = .ok default st := rfl
  have hdv : DefaultMPAMinfo .PIdSpace_NonSecure st =
      .ok ⟨.PIdSpace_NonSecure, DefaultPARTID, DefaultPMG⟩ st := rfl
  simp only [NewAccDesc, GenMPAMcurEL, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get, hps, hel, hv, e.ss, e.mpam, hdv]
  rfl

theorem Env.gpr (e : Env st) (op : MemOp) (tag : Bool) :
    CreateAccDescGPR op false false tag st = .ok (desc .AccessType_GPR op tag) st := by
  simp [CreateAccDescGPR, e.new, tme e.core, andM, toBool, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem Env.simd (e : Env st) (op : MemOp) (tag : Bool) :
    CreateAccDescASIMD op false tag st = .ok (desc .AccessType_ASIMD op tag) st := by
  simp [CreateAccDescASIMD, e.new, tme e.core, InStreamingMode, HaveSME, isFeat _ st e.fp.feat, fv_sme,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

def Data (d : AccessDescriptor) : Prop :=
  (d.acctype == AccessType.AccessType_GCS) = false ∧ d.rcw = false ∧ d.ls64 = false ∧
  (d.exclusive || d.atomicop) = false ∧ (d.acqsc || d.acqpc || d.relsc) = false

theorem gpr_data (op : MemOp) (tag : Bool) : Data (desc .AccessType_GPR op tag) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem simd_data (op : MemOp) (tag : Bool) : Data (desc .AccessType_ASIMD op tag) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Env.noFault (e : Env st) {d : AccessDescriptor} (hd : Data d) (a : W64) (n : Int) :
    AArch64_UnalignedAccessFaults d a n st = .ok false st := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hd
  simp only [AArch64_UnalignedAccessFaults, e.unaligned, h1, h2, h3, h4, h5, bind, EStateM.bind,
    pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]

theorem Env.sp (e : Env st) (ha : st.regs.get? SP_EL0 = some a) : SP_read () st = .ok a st := by
  obtain ⟨ps,hps,_,_,hsp⟩ := e.ps
  simp [SP_read, PreSail.readReg, bind, EStateM.bind, pure, EStateM.pure, get, getThe,
    MonadStateOf.get, EStateM.get, ha, hps, hsp]

end Bridge.Mem
