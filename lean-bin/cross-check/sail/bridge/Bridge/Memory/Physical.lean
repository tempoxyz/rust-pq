import Bridge.Memory.Ram
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def translated (a : W64) : AddressDescriptor :=
  match AArch64_TranslateAddress a default true 1 (default : St) with
  | .ok d _ => d
  | .error _ _ => default

theorem translate (a : W64) (d : AccessDescriptor) (al : Bool) (n : Int) (st : St) :
    AArch64_TranslateAddress a d al n st = .ok (translated a) st := by rfl

theorem nf (a : W64) : IsFault (translated a) = false := by rfl

theorem wb (a : W64) :
    ((translated a).memattrs.memtype == MemType.MemType_Normal) &&
     ((translated a).memattrs.inner.attrs == MemAttr_WB) &&
     ((translated a).memattrs.outer.attrs == MemAttr_WB) = true := by rfl

theorem narrow {D : Bytes} {a : W64} {n : Nat} (w : Window D a n) (hn : 0 < n) :
    pa_bits (pa a) = a := by
  have h := w.bound
  apply BitVec.eq_of_toNat_eq
  simp [pa_bits, pa, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb]
  omega

variable {a : W64} {n : Nat} {D : Bytes} {st st' : St}

theorem rawRead (d : AccessDescriptor) (v : BitVec (8*n))
    (h : emulator_read_mem 64 (pa_bits (pa a)) n st = .ok v st) :
    Functions.sail_mem_read (read_request d none n a (pa a)) st =
      .ok (.Ok (v,none)) st := by
  simp only [Functions.sail_mem_read, __monomorphize, ite_self, bind, EStateM.bind, pure, EStateM.pure,
    show (read_request d none n a (pa a)).tag = false from rfl, Bool.false_eq_true, ↓reduceIte,
    read_mem_exclusive_, read_mem_ifetch_, read_mem_, emulator_read_mem_ifetch,
    emulator_read_mem_exclusive, read_request, Int.toNat_natCast, BitVec.setWidth_eq]
  erw [ite_self, h]

theorem rawWrite (d : AccessDescriptor) (v : BitVec (8*n))
    (h : emulator_write_mem 64 (pa_bits (pa a)) n v st = .ok true st') :
    Functions.sail_mem_write (write_request d none n a (pa a) v) st =
      .ok (.Ok (some true)) st' := by
  simp only [Functions.sail_mem_write, __monomorphize, ite_self, bind, EStateM.bind, pure, EStateM.pure,
    show (write_request d none n a (pa a) v).value = some v from rfl,
    show (write_request d none n a (pa a) v).tag = none from rfl, write_mem_exclusive_, write_mem_,
    write_request, emulator_write_mem_exclusive, Int.toNat_natCast, BitVec.setWidth_eq]
  erw [h]

theorem physicalRead (w : Window D a n) (hn : 0 < n) (d : AccessDescriptor)
    (v : BitVec (8*n)) (h : emulator_read_mem 64 a n st = .ok v st) :
    PhysMemRead (translated a) n d none st =
      .ok (CreatePhysMemRetStatus Fault.Fault_None, v) st := by
  have hg := w.gic 0 hn
  have hu := w.uart 0 hn
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hg hu
  have hr := rawRead (a := a) (n := n) (st := st) d v (by rw [narrow w hn]; exact h)
  unfold PhysMemRead
  erw [hg, hu]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
  erw [hr]; rfl

theorem physicalWrite (w : Window D a n) (hn : 0 < n) (d : AccessDescriptor)
    (v : BitVec (8*n)) (h : emulator_write_mem 64 a n v st = .ok true st') :
    PhysMemWrite (translated a) n d none v st =
      .ok (CreatePhysMemRetStatus Fault.Fault_None) st' := by
  have hg := w.gic 0 hn
  have hu := w.uart 0 hn
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hg hu
  have hr := rawWrite (a := a) (n := n) (st := st) (st' := st') d v (by rw [narrow w hn]; exact h)
  unfold PhysMemWrite
  erw [hg, hu]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
  erw [hr]; rfl

end Bridge.Mem
