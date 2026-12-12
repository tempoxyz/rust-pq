import Bridge.Memory.Read
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {st : St} {D : Bytes} {a : W64} {d : AccessDescriptor}

theorem writeOne (e : Env st) (w : Window D a 1) (d : AccessDescriptor) (al : Bool)
    (b : BitVec 8) :
    AArch64_MemSingle_set a 1 d al b st = .ok () {st with mem := st.mem.insert a.toNat b} := by
  exact singleWrite e.core w (by decide) (by unfold SizeOK; decide) (align1 a) d al b
    (by simpa using out1 a b st)

theorem writeAt {n : Nat} (e : Env st) (w : Window D a n) (d : AccessDescriptor)
    (i : Nat) (hi : i < n) (b : BitVec 8) (μ : Bytes) :
    AArch64_MemSingle_set (a + BitVec.ofNat 64 i) 1 d true b {st with mem := μ} =
      .ok () {st with mem := μ.insert (a.toNat + i) b} := by
  have h := writeOne (e.withMem μ) (w.shift i 1 hi) d true b
  rw [w.add i (by omega)] at h
  exact h

theorem write4a (e : Env st) (w : Window D a 4) (d : AccessDescriptor)
    (h : IsAligned__1 a 4 = true) (b : W32) :
    Mem_set a 4 d b st = .ok () {st with mem := put4 st.mem a.toNat b} := by
  have r := singleWrite (st' := {st with mem := put4 st.mem a.toNat b}) e.core w (by decide)
    (by unfold SizeOK; decide) h d true b (by simpa using out4 a b st)
  simp (config := {decide := true}) [Mem_set, Mem_set__2, uc, uv, ub, h, PreSail.sail_assert,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, lse e.core, e.little, r]

theorem write8 (e : Env st) (w : Window D a 8) (d : AccessDescriptor) (h : a.toNat % 8 = 0) (b : W64) :
    Mem_set a 8 d b st = .ok () {st with mem := put8 st.mem a.toNat b} := by
  have ha : IsAligned__1 a 8 = true := (align a 8 (by decide)).2 h
  have r := singleWrite (st' := {st with mem := put8 st.mem a.toNat b}) e.core w (by decide)
    (by unfold SizeOK; decide) ha d true b (by simpa using out8 a b st)
  simp (config := {decide := true}) [Mem_set, Mem_set__2, uc, uv, ub, ha, PreSail.sail_assert,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, lse e.core, e.little, r]

theorem write4u (e : Env st) (w : Window D a 4) (hd : Data d)
    (h : IsAligned__1 a 4 = false) (b : W32) :
    Mem_set a 4 d b st = .ok () {st with mem := put4 st.mem a.toNat b} := by
  have r := writeOne e (w.take 1 (by decide)) d false
  simp (config := {decide := true}) [Mem_set, Mem_set__2, uc, uv, ub, h, PreSail.sail_assert, e.noFault hd,
    andM, toBool, bind, EStateM.bind, pure, EStateM.pure, lse e.core, e.little, e.lrcpc, r, noneDev]
  simp only [forIn, instForInOfForIn', ForIn'.forIn', IntRange.forIn']
  simp (config := {decide := true}) [IntRange.forIn'.loop.eq_1, devEq, Sail.BitVec.addInt,
    bind, EStateM.bind, pure, EStateM.pure, writeAt e w d 1 (by decide), writeAt e w d 2 (by decide),
    writeAt e w d 3 (by decide), put4, Sail.BitVec.extractLsb]
  rfl

theorem write4 (e : Env st) (w : Window D a 4) (hd : Data d) (b : W32) :
    Mem_set a 4 d b st = .ok () {st with mem := put4 st.mem a.toNat b} := by
  cases h : IsAligned__1 a 4 with
  | false => exact write4u e w hd h b
  | true => exact write4a e w d h b

private theorem subword {n k i len j : Nat} {b : BitVec n} (h : i + k ≤ len) :
    (b.extractLsb' j len).extractLsb' i k = b.extractLsb' (j + i) k := by
  ext p hp
  simp [show i + p < len by omega, Nat.add_assoc]

theorem write16u (e : Env st) (w : Window D a 16) (hd : Data d)
    (h : IsAligned__1 a 8 = false) (b : BitVec 128) :
    Mem_set a 16 d b st = .ok () {st with mem := put16 st.mem a.toNat b} := by
  have h16 : IsAligned__1 a 16 = false := by
    apply Bool.eq_false_iff.mpr
    intro h16
    have he := (align a 16 (by decide)).1 h16
    have ht : IsAligned__1 a 8 = true := (align a 8 (by decide)).2 (by omega)
    simp [h] at ht
  have r := writeOne e (w.take 1 (by decide)) d false
  simp (config := {decide := true}) [Mem_set, Mem_set__2, uc, uv, ub, h16, h, PreSail.sail_assert,
    e.noFault hd, andM, toBool, bind, EStateM.bind, pure, EStateM.pure, lse e.core, e.little,
    e.lrcpc, r, noneDev]
  simp only [forIn, instForInOfForIn', ForIn'.forIn', IntRange.forIn']
  simp (config := {decide := true}) [IntRange.forIn'.loop.eq_1, devEq, Sail.BitVec.addInt,
    bind, EStateM.bind, pure, EStateM.pure,
    writeAt e w d 1 (by decide), writeAt e w d 2 (by decide), writeAt e w d 3 (by decide),
    writeAt e w d 4 (by decide), writeAt e w d 5 (by decide), writeAt e w d 6 (by decide),
    writeAt e w d 7 (by decide), writeAt e w d 8 (by decide), writeAt e w d 9 (by decide),
    writeAt e w d 10 (by decide), writeAt e w d 11 (by decide), writeAt e w d 12 (by decide),
    writeAt e w d 13 (by decide), writeAt e w d 14 (by decide), writeAt e w d 15 (by decide), Sail.BitVec.extractLsb]
  simp (disch := decide) only [put16, put8, put4, subword]
  rfl

theorem write16a (e : Env st) (w : Window D a 16) (tag : Bool)
    (h : IsAligned__1 a 8 = true) (b : BitVec 128) :
    Mem_set a 16 (desc .AccessType_ASIMD .MemOp_STORE tag) b st =
      .ok () {st with mem := put16 st.mem a.toNat b} := by
  let d := desc .AccessType_ASIMD .MemOp_STORE tag
  have hd : Data d := simd_data _ _
  have hsimd : (d.acctype == .AccessType_ASIMD) = true := rfl
  have h' := (align a 8 (by decide)).1 h
  have h8' := (align (a + BitVec.ofNat 64 8) 8 (by decide)).2 (by rw [w.add 8 (by decide)]; omega)
  have l := w.take 8 (by decide)
  have r := w.shift 8 8 (by decide)
  let t : St := {st with mem := put8 st.mem a.toNat (b.extractLsb' 0 64)}
  let final : St := {st with mem := put16 st.mem a.toNat b}
  change Mem_set a 16 d b st = _
  cases hal : IsAligned__1 a 16 with
  | _ =>
    have hl := singleWrite (st' := t) e.core l (by decide) (by unfold SizeOK; decide) h d
      (IsAligned__1 a 16) (b.extractLsb' 0 64) (by simpa [t] using out8 a (b.extractLsb' 0 64) st)
    have hr := singleWrite (st' := final) (e.withMem t.mem).core r (by decide)
      (by unfold SizeOK; decide) h8' d (IsAligned__1 a 16) (b.extractLsb' 64 64) (by
        have ho := out8 (a + BitVec.ofNat 64 8) (b.extractLsb' 64 64) t
        rw [w.add 8 (by decide)] at ho
        simpa [final, put16, t] using ho)
    rw [hal] at hl hr
    simp (config := {decide := true}) [Mem_set, Mem_set__2, uc, uv, ub, hal, h, hsimd, PreSail.sail_assert,
      andM, toBool, bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.addInt, e.little,
      e.noFault hd, show Int.ediv 16 2 = 8 from rfl]
    erw [hl]
    simp only [EStateM.bind]
    exact hr

theorem write16 (e : Env st) (w : Window D a 16) (tag : Bool) (b : BitVec 128) :
    Mem_set a 16 (desc .AccessType_ASIMD .MemOp_STORE tag) b st =
      .ok () {st with mem := put16 st.mem a.toNat b} := by
  cases h : IsAligned__1 a 8 with
  | false => exact write16u e w (simd_data _ _) h b
  | true => exact write16a e w tag h b

end Bridge.Mem
