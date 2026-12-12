import Bridge.Memory.Access
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem align (a : W64) (n : Nat) (hn : n = 1 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    IsAligned__1 a n = true ↔ a.toNat % n = 0 := by
  have ha := a.isLt
  have div : fdiv_int (Sail.BitVec.toNatInt a) n = ((a.toNat / n : Nat) : Int) := by
    unfold fdiv_int
    split
    · rename_i h; have hh := (Bool.and_eq_true _ _).mp h; have hh1 := of_decide_eq_true hh.1
      exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg a.toNat) hh1)
    split
    · rename_i h; have hh := (Bool.and_eq_true _ _).mp h; have hh1 := of_decide_eq_true hh.2
      exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) hh1)
    simp [Int.tdiv, Sail.BitVec.toNatInt]
  simp only [IsAligned__1, beq_iff_eq, ← BitVec.toNat_inj]
  unfold Align_bits Align_int
  erw [div]
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp [Slice_int, get_slice_int, BitVec.length] <;> omega

theorem align1 (a : W64) : IsAligned__1 a 1 = true :=
  (align a 1 (.inl rfl)).2 (by omega)

theorem Env.checkSP {st : St} (e : Env st) {a : W64}
    (ha : st.regs.get? SP_EL0 = some a) (h : a.toNat % 16 = 0) :
    CheckSPAlignment () st = .ok () st := by
  have hal := (align a 16 (by decide)).2 h
  have he : a = Align_bits a 16 := beq_iff_eq.mp hal
  obtain ⟨ps,hps,hel,_,_⟩ := e.ps
  simp [CheckSPAlignment, e.sp ha, ub, PreSail.readReg, bind, EStateM.bind, pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get, hps, hel, e.sctl, EL0, ← he]

end Bridge.Mem
