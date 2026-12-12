import Bridge.Memory.Physical
import Bridge.Memory.Bytes
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Configuration needed inside a physical memory access. Features such
as MTE, transactional memory and LSE2 are off in this Sail instance. -/
structure Core (st : St) : Prop where
  f : st.regs.get? FeatureImpl = some featureVec
  spe : st.regs.get? SPESampleInFlight = some false

variable {st st' : St} {a : W64} {n : Nat} {D : Bytes}

theorem Core.withMem (e : Core st) (μ : Bytes) : Core {st with mem := μ} := ⟨e.f,e.spe⟩

theorem lse (e : Core st) : HaveLSE2Ext () st = .ok false st := by
  simp [HaveLSE2Ext, IsFeatureImplemented, bind, EStateM.bind, PreSail.readReg, get,
        getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, e.f]
  decide +kernel

theorem mte (e : Core st) : HaveMTE2Ext () st = .ok false st := by
  simp [HaveMTE2Ext, IsFeatureImplemented, bind, EStateM.bind, PreSail.readReg, get,
        getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, e.f]
  decide +kernel

theorem tme (e : Core st) : HaveTME () st = .ok false st := by
  simp [HaveTME, IsFeatureImplemented, bind, EStateM.bind, PreSail.readReg, get,
        getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, e.f]
  decide +kernel

theorem spe (e : Core st) :
    (PreSail.readReg SPESampleInFlight : SailM Bool) st = .ok false st := by
  simp [PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind,
    pure, EStateM.pure, e.spe]

theorem uret (st : St) : ∃ x, undefined_PhysMemRetStatus () st = .ok x st := ⟨_,rfl⟩

theorem ub (st : St) : undefined_bool () st = .ok false st := rfl

theorem uv (st : St) (n : Nat) : undefined_bitvector n st = .ok (BitVec.zero n) st := rfl

def SizeOK (n : Nat) : Prop :=
  ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16))))) = true

theorem rok : IsFault__2 (CreatePhysMemRetStatus Fault.Fault_None) = false := rfl

theorem singleRead (e : Core st) (w : Window D a n) (hn : 0 < n) (hs : SizeOK n)
    (ha : IsAligned__1 a n = true) (d : AccessDescriptor) (al : Bool)
    (v : BitVec (8*n)) (h : emulator_read_mem 64 a n st = .ok v st) :
    AArch64_MemSingle_read__1 a n d al false st = .ok (v.setWidth (n*8)) st := by
  have hr := physicalRead w hn d v h
  obtain ⟨u, hu⟩ := uret st
  unfold SizeOK at hs
  simp only [AArch64_MemSingle_read__1, PreSail.sail_assert, bind, EStateM.bind, pure, EStateM.pure,
    hs, ha, lse e, mte e, tme e, spe e, hu, ub, uv, translate, nf, wb, hr, rok,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

  erw [wb]
  simp only [↓reduceIte, EStateM.bind, EStateM.pure, hu, hr, rok, Bool.false_eq_true]


theorem singleWrite (e : Core st) (w : Window D a n) (hn : 0 < n) (hs : SizeOK n)
    (ha : IsAligned__1 a n = true) (d : AccessDescriptor) (al : Bool)
    (v : BitVec (n*8)) (h : emulator_write_mem 64 a n (v.setWidth (8*n)) st = .ok true st') :
    AArch64_MemSingle_set__1 a n d al false v st = .ok () st' := by
  have hr := physicalWrite w hn d _ h
  obtain ⟨u, hu⟩ := uret st
  unfold SizeOK at hs
  simp only [AArch64_MemSingle_set__1, PreSail.sail_assert, bind, EStateM.bind, pure, EStateM.pure,
    hs, ha, lse e, mte e, tme e, spe e, hu, ub, uv, translate, nf, wb, hr, rok,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  erw [wb]
  simp only [↓reduceIte, EStateM.bind, EStateM.pure, hu, hr, rok, Bool.false_eq_true]

end Bridge.Mem
