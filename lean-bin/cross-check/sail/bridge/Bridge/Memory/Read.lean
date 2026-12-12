import Bridge.Memory.Alignment
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {st : St} {m : RpqBinary.Mem} {D : Bytes} {a : W64} {d : AccessDescriptor}

theorem Env.lrcpc (e : Env st) : HaveLRCPC3Ext () st = .ok false st := by
  simp [HaveLRCPC3Ext, isFeat _ st e.fp.feat]; decide +kernel

theorem uc (st : St) : undefined_Constraint () st = .ok .Constraint_NONE st := rfl
theorem noneDev (st : St) :
    ConstrainUnpredictable .Unpredictable_DEVPAGE2 st = .ok .Constraint_NONE st := rfl

theorem readOne (e : Env st) (w : Window D a 1) (c : Coherent m st.mem D)
    (d : AccessDescriptor) (al : Bool) :
    AArch64_MemSingle_read a 1 d al st = .ok (m a) st := by
  have h := singleRead e.core w (by decide) (by unfold SizeOK; decide) (align1 a) d al _ (byte1 c w)
  simpa only [AArch64_MemSingle_read, Nat.reduceMul, BitVec.setWidth_eq] using h

theorem read4a (e : Env st) (w : Window D a 4) (c : Coherent m st.mem D) (d : AccessDescriptor)
    (h : IsAligned__1 a 4 = true) :
    Mem_read a 4 d st = .ok (read32 m a) st := by
  have r := singleRead e.core w (by decide) (by unfold SizeOK; decide) h d true _ (byte4 c w)
  simp (config := {decide := true}) [Mem_read, Mem_read__2, uc, uv, h, PreSail.sail_assert,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, lse e.core, e.little, r]

private theorem join4 (a b c d : BitVec 8) :
    Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange 0#32 7 0 a) 15 8 b) 23 16 c) 31 24 d =
      d ++ c ++ b ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem devEq : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := by decide

theorem read4u (e : Env st) (w : Window D a 4) (c : Coherent m st.mem D) (hd : Data d)
    (h : IsAligned__1 a 4 = false) :
    Mem_read a 4 d st = .ok (read32 m a) st := by
  have r := readOne e (w.take 1 (by decide)) c d false
  simp (config := {decide := true}) [Mem_read, Mem_read__2, uc, uv, h, PreSail.sail_assert, e.noFault hd,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, lse e.core, e.little, e.lrcpc, r, noneDev]

  have r1 := readOne e (w.shift 1 1 (by decide)) c d true
  have r2 := readOne e (w.shift 2 1 (by decide)) c d true
  have r3 := readOne e (w.shift 3 1 (by decide)) c d true
  simp only [forIn, instForInOfForIn', ForIn'.forIn', IntRange.forIn']
  simp (config := {decide := true}) [IntRange.forIn'.loop.eq_1, devEq, Sail.BitVec.addInt,
    bind, EStateM.bind, pure, EStateM.pure, r1, r2, r3, e.little, join4, read32]

theorem read4 (e : Env st) (w : Window D a 4) (c : Coherent m st.mem D) (hd : Data d) :
    Mem_read a 4 d st = .ok (read32 m a) st := by
  cases h : IsAligned__1 a 4 with
  | false => exact read4u e w c hd h
  | true => exact read4a e w c d h

/-- All doubleword and Q loads in this slice are SP-relative, with
multiples of eight as offsets. Only the 32-bit loads can be unaligned. -/
theorem read8 (e : Env st) (w : Window D a 8) (c : Coherent m st.mem D) (d : AccessDescriptor)
    (h : a.toNat % 8 = 0) :
    Mem_read a 8 d st = .ok (read64 m a) st := by
  have ha : IsAligned__1 a 8 = true := (align a 8 (by decide)).2 h
  have r := singleRead e.core w (by decide) (by unfold SizeOK; decide) ha d true _ (byte8 c w)
  simp (config := {decide := true}) [Mem_read, Mem_read__2, uc, uv, ha, PreSail.sail_assert,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, lse e.core, e.little, r]

theorem read16 (e : Env st) (w : Window D a 16) (c : Coherent m st.mem D) (tag : Bool)
    (h : a.toNat % 16 = 0) :
    Mem_read a 16 (desc .AccessType_ASIMD .MemOp_LOAD tag) st = .ok (read128 m a) st := by
  let d := desc .AccessType_ASIMD .MemOp_LOAD tag
  have h16 : IsAligned__1 a 16 = true := (align a 16 (by decide)).2 h
  have h8 : IsAligned__1 a 8 = true := (align a 8 (by decide)).2 (by omega)
  have h8' := (align (a + BitVec.ofNat 64 8) 8 (by decide)).2 (by rw [w.add 8 (by decide)]; omega)
  have l := w.take 8 (by decide)
  have r := w.shift 8 8 (by decide)
  have hl := singleRead e.core l (by decide) (by unfold SizeOK; decide) h8 d true _ (byte8 c l)
  have hr := singleRead e.core r (by decide) (by unfold SizeOK; decide) h8' d true _ (byte8 c r)
  have hsimd : (d.acctype == .AccessType_ASIMD) = true := rfl
  change Mem_read a 16 d st = _
  simp (config := {decide := true}) [Mem_read, Mem_read__2, uc, uv, h16, h8, hsimd, PreSail.sail_assert,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.addInt, e.little,
    show Int.ediv 16 2 = 8 from rfl, hl, hr, read128]

  erw [hl]
  simp only [EStateM.bind]
  erw [hr]
  simp [e.little,EStateM.pure,EStateM.bind] <;> rfl

end Bridge.Mem
