import Bridge.Memory.Registers
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Exact data footprint of a decoded load/store. Only bases using SP impose
alignment; there is no data alignment requirement. Address arithmetic is
modular, then the accessed range must be normal mapped RAM. -/
def Safe (D : Bytes) (s : S) : Instr → Prop
  | .ldp n _ _ rn off | .stp n _ _ rn off =>
      (rn = 31 → s.sp.toNat % 16 = 0) ∧ Window D (XSP s rn + BitVec.ofInt 64 off) (2*n)
  | .ldrImm sf _ rn off | .strImm sf _ rn off =>
      (rn = 31 → s.sp.toNat % 16 = 0) ∧ Window D (XSP s rn + BitVec.ofNat 64 off) (if sf then 8 else 4)
  | .ldrReg false _ rn rm false =>
      (rn = 31 → s.sp.toNat % 16 = 0) ∧ Window D (XSP s rn + X s rm) 4
  | _ => False

/-- One-word correspondence including all 31 X registers, SP, PC, flags,
all Q registers, the system configuration and the *entire* Sail byte map.
The selected word must actually decode in the hand model. -/
def StepSimM (w : W32) : Prop :=
  ∃ i, decode w = some i ∧ ∀ (s : S) (st : St),
    Rel s st → Env st → QRel s st → Coherent s.mem st.mem st.mem → Safe st.mem s i →
    ∃ s' st', exec i s = some s' ∧ (bridge_step w).run st = .ok () st' ∧
      Rel s' st' ∧ Env st' ∧ QRel s' st' ∧ Coherent s'.mem st'.mem st.mem

def Body (i : Instr) (op : SailM Unit) : Prop :=
  ∀ (D : Bytes) (s : S) (st : St), Match D s st → Safe D s i →
    ∃ t st', exec i s = some (next t) ∧ op st = .ok () st' ∧ Match D t st'

theorem certify {w : W32} {i : Instr} {op : SailM Unit} (j : Int)
    (hd : decode w = some i) (hb : Body i op)
    (hdec : ∀ pc st, __DecodeA64 pc w (init st) = op (start st j)) : StepSimM w := by
  refine ⟨i,hd,?_⟩
  intro s st h e v c hw
  obtain ⟨t,st',r,hop,m⟩ := hb _ _ _ (beginStep h e v c j) hw
  have hm := m.inc
  refine ⟨_,_,r,?_,hm.rel,hm.env,hm.vec,hm.mem⟩
  have hpc : (init st).regs.get? _PC = some s.pc := by
    simp [init, set, Std.ExtDHashMap.get?_insert, h.pc]
  have hh := (hdec s.pc.toNat st).trans hop
  unfold init set at hh hpc
  simp only [bridge_step, EStateM.run, bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get,
    getThe, MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, pure, EStateM.pure, hpc, hh, m.bt, m.rel.pc, Bool.not_false, ↓reduceIte]
  simp [set, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.addInt]

theorem base_ok {s : S} {rn : Nat} (h : rn = 31 → s.sp.toNat % 16 = 0) :
    base s rn = some (XSP s rn) := by
  by_cases hr : rn = 31
  · simp [base, XSP, hr, h hr]
  · simp [base, XSP, hr]

theorem Match.el0 {s : S} {st : St} {D : Bytes} (h : Match D s st) :
    ∃ ps : ProcState, (PreSail.readReg PSTATE : SailM ProcState) st = .ok ps st ∧ ps.EL = 0#2 := by
  obtain ⟨ps,hps,he,_⟩ := h.env.ps
  refine ⟨ps,?_,he⟩
  simp [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure, hps]

theorem Match.addr {s : S} {st : St} {D : Bytes} {rn : Nat} (h : Match D s st)
    (hr : rn ≤ 31) (ha : rn = 31 → s.sp.toNat % 16 = 0) :
    (if (rn == 31) = true then (do CheckSPAlignment (); SP_read ()) else X_read rn 64 : SailM W64) st =
      .ok (XSP s rn) st := by
  by_cases h31 : rn = 31
  · simp [h31, bind, EStateM.bind, h.env.checkSP h.rel.sp (ha h31), h.env.sp h.rel.sp, XSP]
  · simp [h31, getX64 h.rel rn (by omega), XSP]

theorem aligned_addr {s : S} {off : W64} (ha : s.sp.toNat % 16 = 0) (ho : off.toNat % 16 = 0) :
    (XSP s 31 + off).toNat % 16 = 0 := by
  simp only [XSP, ite_true, BitVec.toNat_add]; omega

theorem see_init (st : St) : (init st).regs.get? SEE = some (-1) := by
  simp [init, set, Std.ExtDHashMap.get?_insert]

/-- Reduce the official Sail top-level decoder (including SEE guards) on
a concrete word. The last reduction checks every decoded executor argument. -/
macro "memory_decode" : tactic => `(tactic| (
  intro pc st
  simp (config := {decide := true}) [__DecodeA64, __DecodeA64_LoadStore, bind, EStateM.bind, pure,
    EStateM.pure, andM, toBool, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get, EStateM.get,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, see_init, Sail.BitVec.extractLsb,
    BitVec.extractLsb]
  rfl))

end Bridge.Mem
