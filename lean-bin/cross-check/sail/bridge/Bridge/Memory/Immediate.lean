import Bridge.Memory.Simulation
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem loadNP : (MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) = true := rfl
private theorem storeNP : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := rfl

theorem ldr32 (t n off : Nat) (ht : t < 31) (hn : n ≤ 31) :
    Body (.ldrImm false t n off)
      (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
        32 .MemOp_LOAD n false (BitVec.ofNat 64 off) false 32 false false t (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr hn ha
  have hr := read4 m.env w m.mem (gpr_data .MemOp_LOAD (n != 31))
  let v := read32 s.mem (XSP s n + BitVec.ofNat 64 off)
  have hm := m.put t ht (v.setWidth 64)
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, Bool.false_eq_true, ↓reduceIte, v]
  simp only [execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, loadNP,
    Bool.not_false, ↓reduceIte]

  erw [hx]
  simp only [EStateM.bind, Bool.false_eq_true, ↓reduceIte]
  erw [hr]
  simp (config := {decide := true}) [bind, EStateM.bind, pure, EStateM.pure, PreSail.sail_assert,
    Sail.BitVec.zeroExtend, setX32 st t ht, spe hm.env.core, v]

theorem ldr64 (t n off : Nat) (ht : t < 31) (hn : n = 31)
    (ho : (BitVec.ofNat 64 off).toNat % 16 = 0) :
    Body (.ldrImm true t n off)
      (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
        64 .MemOp_LOAD n false (BitVec.ofNat 64 off) false 64 false false t (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr (by omega) ha
  have al : (XSP s n + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [hn]; have := aligned_addr (s := s) (ha hn) ho; omega
  have hr := read8 m.env w m.mem (desc .AccessType_GPR .MemOp_LOAD (n != 31)) al
  let v := read64 s.mem (XSP s n + BitVec.ofNat 64 off)
  have hm := m.put t ht v
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, ↓reduceIte, v]
  simp only [execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, loadNP, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, Bool.false_eq_true, ↓reduceIte]
  erw [hr]
  simp (config := {decide := true}) [bind, EStateM.bind, pure, EStateM.pure, PreSail.sail_assert,
    Sail.BitVec.zeroExtend, setX64 st t ht, v]
  erw [BitVec.setWidth_eq]
  simp [spe (m.put t ht (read64 s.mem (XSP s n + BitVec.ofNat 64 off))).env.core, EStateM.pure]

theorem str32 (t n off : Nat) (ht : t < 31) (hn : n ≤ 31) :
    Body (.strImm false t n off)
      (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
        32 .MemOp_STORE n false (BitVec.ofNat 64 off) false 32 false false t (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr hn ha
  have hr := write4 m.env w (gpr_data .MemOp_STORE (n != 31)) ((s.r t).setWidth 32)
  have hm := m.write (m.mem.put4 w ((s.r t).setWidth 32))
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, Bool.false_eq_true, ↓reduceIte, X, ite_eq_right (show t ≠ 31 by omega)]
  simp only [execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, storeNP, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte, getX32 m.rel t ht]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, spe hm.env.core, Bool.false_eq_true, ↓reduceIte]

theorem str64 (t n off : Nat) (ht : t < 31) (hn : n = 31)
    (ho : (BitVec.ofNat 64 off).toNat % 16 = 0) :
    Body (.strImm true t n off)
      (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
        64 .MemOp_STORE n false (BitVec.ofNat 64 off) false 64 false false t (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr (by omega) ha
  have al : (XSP s n + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [hn]; have := aligned_addr (s := s) (ha hn) ho; omega
  have hr := write8 m.env w (desc .AccessType_GPR .MemOp_STORE (n != 31)) al (s.r t)
  have hm := m.write (m.mem.put8 w (s.r t))
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, ↓reduceIte, X, ite_eq_right (show t ≠ 31 by omega)]
  simp only [execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, storeNP, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte, getX64 m.rel t ht]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, spe hm.env.core, Bool.false_eq_true, ↓reduceIte]

private theorem offset64 {s : S} {st : St} (h : Rel s st) (rm : Nat) (hrm : rm < 31) :
    ExtendReg rm .ExtendType_UXTX 0 64 st = .ok (s.r rm) st := by
  have hu : undefined_int () st = .ok 0 st := rfl
  simp (config := {decide := true}) [ExtendReg, Extend, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, getX64 h rm hrm, ub, hu, Sail.BitVec.zeroExtend, Sail.BitVec.length,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Zeros]
  change ((s.r rm).extractLsb' 0 64).setWidth 64 = s.r rm
  simp

theorem ldrRegister (t n rm : Nat) (ht : t < 31) (hn : n ≤ 31) (hrm : rm < 31) :
    Body (.ldrReg false t n rm false)
      (execute_aarch64_instrs_memory_single_general_register 32 .ExtendType_UXTX rm .MemOp_LOAD n
        false false 32 false 0 false t true false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr hn ha
  have hxr : X s rm = s.r rm := by simp [X, show rm ≠ 31 by omega]
  rw [hxr] at w
  have hr := read4 m.env w m.mem (gpr_data .MemOp_LOAD true)
  let v := read32 s.mem (XSP s n + s.r rm)
  have hm := m.put t ht (v.setWidth 64)
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, Bool.false_eq_true, ↓reduceIte, v, hxr]
  simp only [execute_aarch64_instrs_memory_single_general_register, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, loadNP,
    Bool.not_false, ↓reduceIte, show ExtendReg rm .ExtendType_UXTX (↑(0:Nat)) 64 st = .ok (s.r rm) st from offset64 m.rel rm hrm]
  erw [hx]
  simp only [EStateM.bind, Bool.false_eq_true, ↓reduceIte]
  erw [hr]
  simp (config := {decide := true}) [bind, EStateM.bind, pure, EStateM.pure, PreSail.sail_assert,
    Sail.BitVec.zeroExtend, setX32 st t ht, spe hm.env.core, v]

end Bridge.Mem
