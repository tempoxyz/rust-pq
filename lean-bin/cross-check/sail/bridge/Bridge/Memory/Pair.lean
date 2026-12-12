import Bridge.Memory.Simulation
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem afterAccess {st : St} (h : Core st) :
    (do
      if ← readReg SPESampleInFlight then SPESampleGeneralPurposeLoadStore () else pure () : SailM Unit) st =
      .ok () st := by
  simp [bind, EStateM.bind, spe h, pure, EStateM.pure]

theorem add0 (a : W64) : Sail.BitVec.addInt a 0 = a := by simp [Sail.BitVec.addInt]

theorem ldp32 (t u n : Nat) (off : Int) (ht : t < 31) (hu : u < 31) (hn : n ≤ 31) :
    Body (.ldp 4 t u n off)
      (execute_aarch64_instrs_memory_pair_general_post_idx 32 .MemOp_LOAD n false
        (BitVec.ofInt 64 off) false false false t u (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr hn ha
  let a := XSP s n + BitVec.ofInt 64 off
  let hd := gpr_data .MemOp_LOAD (n != 31)
  have hl := read4 m.env (w.take 4 (by decide)) m.mem hd
  have hr := read4 m.env (w.shift 4 4 (by decide)) m.mem hd
  let x := read32 s.mem a
  let y := read32 s.mem (a + 4#64)
  have hm := (m.put t ht (x.setWidth 64)).put u hu (y.setWidth 64)
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, ↓reduceIte]; rfl
  simp only [execute_aarch64_instrs_memory_pair_general_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, lse m.env.core, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, add0]
  erw [hl]
  simp only [EStateM.bind, EStateM.pure]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul,
    BitVec.setWidth_eq, setX32 st t ht, setX32 _ u hu]
  erw [BitVec.setWidth_eq x, BitVec.setWidth_eq y]
  exact afterAccess hm.env.core

theorem stp32 (t u n : Nat) (off : Int) (ht : t < 31) (hu : u < 31) (hn : n ≤ 31) :
    Body (.stp 4 t u n off)
      (execute_aarch64_instrs_memory_pair_general_post_idx 32 .MemOp_STORE n false
        (BitVec.ofInt 64 off) false false false t u (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr hn ha
  let a := XSP s n + BitVec.ofInt 64 off
  let hd := gpr_data .MemOp_STORE (n != 31)
  let x := (s.r t).setWidth 32
  let y := (s.r u).setWidth 32
  have l := w.take 4 (by decide)
  have r := w.shift 4 4 (by decide)
  have hl := write4 m.env l hd x
  have hr := write4 (m.env.withMem (put4 st.mem a.toNat x)) r hd y
  have hm := m.write ((m.mem.put4 l x).put4 r y)
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, ↓reduceIte, X, ite_eq_right (show t ≠ 31 by omega),
      ite_eq_right (show u ≠ 31 by omega)]; rfl
  simp only [execute_aarch64_instrs_memory_pair_general_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, lse m.env.core, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, add0, getX32 m.rel t ht, getX32 m.rel u hu]
  erw [hl]
  simp only [EStateM.bind, EStateM.pure]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
  exact afterAccess hm.env.core

theorem ldp64 (t u n : Nat) (off : Int) (ht : t < 31) (hu : u < 31) (hn : n = 31)
    (ho : (BitVec.ofInt 64 off).toNat % 16 = 0) :
    Body (.ldp 8 t u n off)
      (execute_aarch64_instrs_memory_pair_general_post_idx 64 .MemOp_LOAD n false
        (BitVec.ofInt 64 off) false false false t u (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr (by omega) ha
  let a := XSP s n + BitVec.ofInt 64 off
  have ha0 : a.toNat % 16 = 0 := by unfold a; rw [hn]; exact aligned_addr (s := s) (ha hn) ho
  have ha1 : a.toNat % 8 = 0 := by omega
  have ha2 : (a + BitVec.ofNat 64 8).toNat % 8 = 0 := by
    unfold a; rw [w.add 8 (by decide)]; unfold a at ha0; omega
  let hd := desc .AccessType_GPR .MemOp_LOAD (n != 31)
  have hl := read8 m.env (w.take 8 (by decide)) m.mem hd ha1
  have hr := read8 m.env (w.shift 8 8 (by decide)) m.mem hd ha2
  let x := read64 s.mem a
  let y := read64 s.mem (a + 8#64)
  have hm := (m.put t ht x).put u hu y
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, show ¬ (8:Nat) = 4 from by decide, ↓reduceIte]; rfl
  simp only [execute_aarch64_instrs_memory_pair_general_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, lse m.env.core, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, add0]
  erw [hl]
  simp only [EStateM.bind, EStateM.pure]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul,
    BitVec.setWidth_eq, setX64 st t ht, setX64 _ u hu]
  have finish (l r : W64) (hf : Core (putX (putX st t ht l) u hu r)) :
      (do
        if ← readReg SPESampleInFlight then SPESampleGeneralPurposeLoadStore () else pure () : SailM Unit)
        (putX (putX st t ht (l.setWidth 64)) u hu (r.setWidth 64)) =
      .ok () (putX (putX st t ht l) u hu r) := by
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq]; exact afterAccess hf
  exact finish x y hm.env.core

theorem stp64 (t u n : Nat) (off : Int) (ht : t < 31) (hu : u < 31) (hn : n = 31)
    (ho : (BitVec.ofInt 64 off).toNat % 16 = 0) :
    Body (.stp 8 t u n off)
      (execute_aarch64_instrs_memory_pair_general_post_idx 64 .MemOp_STORE n false
        (BitVec.ofInt 64 off) false false false t u (n != 31) false false) := by
  intro D s st m h
  obtain ⟨ha,w⟩ := h
  have hx := m.addr (by omega) ha
  let a := XSP s n + BitVec.ofInt 64 off
  have ha0 : a.toNat % 16 = 0 := by unfold a; rw [hn]; exact aligned_addr (s := s) (ha hn) ho
  have ha1 : a.toNat % 8 = 0 := by omega
  have ha2 : (a + BitVec.ofNat 64 8).toNat % 8 = 0 := by
    unfold a; rw [w.add 8 (by decide)]; unfold a at ha0; omega
  let hd := desc .AccessType_GPR .MemOp_STORE (n != 31)
  let x := s.r t
  let y := s.r u
  have l := w.take 8 (by decide)
  have r := w.shift 8 8 (by decide)
  have hl := write8 m.env l hd ha1 x
  have hr := write8 (m.env.withMem (put8 st.mem a.toNat x)) r hd ha2 y
  have hm := m.write ((m.mem.put8 l x).put8 r y)
  obtain ⟨ps,hp,hel⟩ := m.el0
  refine ⟨_,_,?_,?_,hm⟩
  · simp only [exec,base_ok ha, show ¬ (8:Nat) = 4 from by decide, ↓reduceIte, X, ite_eq_right (show t ≠ 31 by omega),
      ite_eq_right (show u ≠ 31 by omega)]; rfl
  simp only [execute_aarch64_instrs_memory_pair_general_post_idx, uv, bind, EStateM.bind,
    pure, EStateM.pure, hp, hel, EL0, bne_self_eq_false, m.env.gpr, Bool.not_false, ↓reduceIte]
  erw [hx]
  simp only [EStateM.bind, EStateM.pure, lse m.env.core, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, add0, getX64 m.rel t ht, getX64 m.rel u hu]
  erw [hl]
  simp only [EStateM.bind, EStateM.pure]
  erw [hr]
  simp only [EStateM.bind, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
  exact afterAccess hm.env.core

end Bridge.Mem
