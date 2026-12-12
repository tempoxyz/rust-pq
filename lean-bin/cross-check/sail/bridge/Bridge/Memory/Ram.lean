import Bridge.Vector
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)

/-- Sail's finite memory and a total hand memory agree on the mapped RAM
bytes. Preserve even out-of-range entries of the initial map. -/
def Coherent (m : RpqBinary.Mem) (μ D : Bytes) : Prop :=
  ∀ i, μ[i]? = if i < 2^56 then (D[i]?).map (fun _ => m (BitVec.ofNat 64 i)) else D[i]?

def pa (a : W64) : BitVec 56 := Sail.BitVec.extractLsb a 55 0
def page (a : W64) : BitVec 40 := Sail.BitVec.extractLsb (pa a) 55 16

/-- The Sail slice uses flat 56-bit addressing and two device pages.
The footprint is present in full and does not intersect either device. -/
structure Window (D : Bytes) (a : W64) (n : Nat) : Prop where
  bound : a.toNat + n ≤ 2^56
  present : ∀ i, i < n → (D[a.toNat + i]?).isSome
  gic : ∀ i, i < n → (page (a + BitVec.ofNat 64 i) == ZeroExtend1 GIC_BASE) = false
  uart : ∀ i, i < n → (page (a + BitVec.ofNat 64 i) == ZeroExtend1 UART_BASE) = false

variable {m : RpqBinary.Mem} {μ D : Bytes} {a : W64} {n : Nat}

theorem Window.add (w : Window D a n) (i : Nat) (hi : i ≤ n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have := w.bound
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show a.toNat + i < 2^64 by omega)]

theorem Window.shift (w : Window D a n) (i k : Nat) (hi : i + k ≤ n) :
    Window D (a + BitVec.ofNat 64 i) k := by
  have h := w.add i (by omega)
  have := w.bound
  constructor
  · omega
  · intro j hj
    rw [h, Nat.add_assoc]
    exact w.present (i + j) (by omega)
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact w.gic (i + j) (by omega)
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact w.uart (i + j) (by omega)

theorem Window.take (w : Window D a n) (k : Nat) (hk : k ≤ n) : Window D a k := by
  simpa using w.shift 0 k (by omega)

theorem Coherent.get (c : Coherent m μ D) (w : Window D a n) (i : Nat) (hi : i < n) :
    μ.get? (a.toNat + i) = some (m (a + BitVec.ofNat 64 i)) := by
  have h := w.bound
  have p := w.present i hi
  rw [Std.ExtHashMap.get?_eq_getElem?, c, ite_eq_left (by omega)]
  cases he : D[a.toNat + i]? <;> simp only [he, Option.isSome_none, Bool.false_eq_true,
    Option.map_some, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at p ⊢ <;> contradiction

theorem Coherent.put (c : Coherent m μ D) (w : Window D a n)
    (i : Nat) (hi : i < n) (v : BitVec 8) :
    Coherent (write8 m (a + BitVec.ofNat 64 i) v) (μ.insert (a.toNat + i) v) D := by
  have h := w.bound
  intro j
  rw [Std.ExtHashMap.getElem?_insert, c]
  by_cases e : a.toNat + i = j
  · subst j
    have p := w.present i hi
    rw [ite_eq_left (beq_self_eq_true _), ite_eq_left (show a.toNat + i < 2^56 by omega)]
    cases he : D[a.toNat + i]? <;> simp only [he, Option.isSome_none, Bool.false_eq_true,
      Option.map_some, write8, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      ↓reduceIte] at p ⊢ <;> contradiction
  · simp only [beq_iff_eq, ite_eq_right e]
    split
    · have hj : BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 i := by
        intro bad
        have := congrArg BitVec.toNat bad
        rw [w.add i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega
      simp [write8, hj]
    · rfl

def put4 (μ : Bytes) (b : Nat) (v : W32) : Bytes :=
  (((μ.insert b (v.extractLsb' 0 8)).insert (b+1) (v.extractLsb' 8 8)).insert
    (b+2) (v.extractLsb' 16 8)).insert (b+3) (v.extractLsb' 24 8)

def put8 (μ : Bytes) (b : Nat) (v : W64) : Bytes :=
  put4 (put4 μ b (v.extractLsb' 0 32)) (b+4) (v.extractLsb' 32 32)

def put16 (μ : Bytes) (b : Nat) (v : BitVec 128) : Bytes :=
  put8 (put8 μ b (v.extractLsb' 0 64)) (b+8) (v.extractLsb' 64 64)

theorem Coherent.put4 (c : Coherent m μ D) (w : Window D a 4) (v : W32) :
    Coherent (write32 m a v) (Mem.put4 μ a.toNat v) D := by
  have h := c.put w 0 (by decide) (v.extractLsb' 0 8)
  simp at h
  exact ((h.put w 1 (by decide) _).put w 2 (by decide) _).put w 3 (by decide) _

theorem Coherent.put8 (c : Coherent m μ D) (w : Window D a 8) (v : W64) :
    Coherent (write64 m a v) (Mem.put8 μ a.toNat v) D := by
  have h := (c.put4 (w.take 4 (by decide)) (v.extractLsb' 0 32)).put4 (w.shift 4 4 (by decide)) (v.extractLsb' 32 32)
  rw [w.add 4 (by decide)] at h
  exact h

theorem Coherent.put16 (c : Coherent m μ D) (w : Window D a 16) (v : BitVec 128) :
    Coherent (write128 m a v) (Mem.put16 μ a.toNat v) D := by
  have h := (c.put8 (w.take 8 (by decide)) (v.extractLsb' 0 64)).put8 (w.shift 8 8 (by decide)) (v.extractLsb' 64 64)
  rw [w.add 8 (by decide)] at h
  exact h

end Bridge.Mem
