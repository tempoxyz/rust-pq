/-
The 32-byte SHAKE address (`Adrs::full`), as the harness's inlined NEON code builds it.

Rust lays `Adrs` out as `tree: u64` at offset 0, then `layer`, `typ`, `keypair`, `word2`, `word3`
as `u32` at offsets 8 to 24. The code byte-swaps each field with `ushl` by negative shift counts
(read from five `.rodata` tables), narrows with `uzp1`/`xtn`, and stores eight 32-bit words.
`bytesOf_eq` shows those words are `Spec.Adrs.bytes`; `tables_eq_elf` that the shift tables are
the ELF's bytes.

`neon_cell` proves one stored word equal to its byte-swapped field: it unrolls the model's lane
loops, then compares the 32 bits one at a time (no SMT or bit-blasting).
-/
import ProofLib
import Harness.Elf
import Spec.SlhDsa

namespace Harness.Adrs
open Arm64 ProofLib ProofLib.ProgramReflection

/-- A 32-bit word's bytes in big-endian order, read back as a little-endian word. -/
def be32 (x : BitVec 32) : BitVec 32 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8

/-- A 64-bit word's bytes in big-endian order, read back as a little-endian word. -/
def be64 (x : BitVec 64) : BitVec 64 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++
  x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 56 8

/-! ## Normalizing the model's SIMD terms -/

theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl

/-- A 128-bit load is `hi ++ lo`; as a shift and an or, bit simp sees through it. -/
theorem append64 (x y : BitVec 64) : x ++ y = x.setWidth 128 <<< 64 ||| y.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · simp [h]; intro; omega
  · have h1 : i < 128 := by omega
    have h2 : i - 64 < 128 := by omega
    have h3 : y.getLsbD i = false := BitVec.getLsbD_of_ge y i (by omega)
    simp [h, h1, h2, h3]

/-- One bit, at a literal index, of a stored word against its specification. -/
macro "neon_bit" : tactic => `(tactic| (
  simp only [be32, be64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  simp))

set_option hygiene false in
/-- A 32-bit word built by the SIMD code equals its specification, bit by bit. -/
macro "neon_cell" : tactic => `(tactic| (
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
    pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
    List.nil_append, List.cons_append]
  try simp only [append64, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or,
    BitVec.or_zero, BitVec.and_assoc, BitVec.and_self, BitVec.zero_and, BitVec.and_zero]
  all_goals apply BitVec.eq_of_getLsbD_eq
  all_goals intro i hi
  all_goals iterate 32 (
    rcases i with _ | i
    neon_bit)
  all_goals omega))

/-! ## The shift-count tables in `.rodata` -/

/-- The five 16-byte `ushl` count tables (negative counts shift right). -/
abbrev Tables : SepProp :=
  (0x2001c0#64 ↦₆₄ᵣ 0xfffffffffffffff8#64) ∗ (0x2001c8#64 ↦₆₄ᵣ 0#64) ∗
  (0x200220#64 ↦₆₄ᵣ 0xffffffffffffffc8#64) ∗ (0x200228#64 ↦₆₄ᵣ 0xffffffffffffffd0#64) ∗
  (0x200230#64 ↦₆₄ᵣ 0xffffffffffffffe8#64) ∗ (0x200238#64 ↦₆₄ᵣ 0xfffffffffffffff0#64) ∗
  (0x200260#64 ↦₆₄ᵣ 0xffffffffffffffd8#64) ∗ (0x200268#64 ↦₆₄ᵣ 0xffffffffffffffe0#64) ∗
  (0x2002b0#64 ↦₆₄ᵣ 0xfffffff0ffffffe8#64) ∗ (0x2002b8#64 ↦₆₄ᵣ 0x00000000fffffff8#64)

/-- The tables' words are the ELF's bytes (`.rodata` is at file offset `0x190`, address
`0x200190`). -/
theorem tables_eq_elf :
    (Harness.elfBytes.drop 0x1c0).take 16 = unpack64 0xfffffffffffffff8#64 ++ unpack64 0#64 ∧
    (Harness.elfBytes.drop 0x220).take 16 =
      unpack64 0xffffffffffffffc8#64 ++ unpack64 0xffffffffffffffd0#64 ∧
    (Harness.elfBytes.drop 0x230).take 16 =
      unpack64 0xffffffffffffffe8#64 ++ unpack64 0xfffffffffffffff0#64 ∧
    (Harness.elfBytes.drop 0x260).take 16 =
      unpack64 0xffffffffffffffd8#64 ++ unpack64 0xffffffffffffffe0#64 ∧
    (Harness.elfBytes.drop 0x2b0).take 16 =
      unpack64 0xfffffff0ffffffe8#64 ++ unpack64 0x00000000fffffff8#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl_kernel

/-! ## The stored words are `Adrs.bytes` -/

/-- The 32 bytes the code stores, from the Rust fields. -/
def bytesOf (layer : BitVec 32) (tree : BitVec 64) (typ keypair word2 word3 : BitVec 32) :
    List (BitVec 8) :=
  unpack32 (be32 layer) ++ unpack32 0#32 ++ unpack32 ((be64 tree).extractLsb' 0 32) ++
    unpack32 ((be64 tree).extractLsb' 32 32) ++ unpack32 (be32 typ) ++ unpack32 (be32 keypair) ++
    unpack32 (be32 word2) ++ unpack32 (be32 word3)

/-- The specification's address for the Rust fields. -/
def toSpec (layer : BitVec 32) (tree : BitVec 64) (typ keypair word2 word3 : BitVec 32) :
    Spec.Adrs :=
  ⟨layer.toNat, tree.toNat, typ.toNat, keypair.toNat, word2.toNat, word3.toNat⟩

theorem byte_eq {w : Nat} (x : BitVec w) (k : Nat) :
    x.extractLsb' k 8 = BitVec.ofNat 8 (x.toNat >>> k) := rfl

set_option maxHeartbeats 4000000 in
theorem unpack32_be32 (x : BitVec 32) : unpack32 (be32 x) = Spec.toByte x.toNat 4 := by
  simp only [unpack32, Spec.toByte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  (rw [← byte_eq]
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   iterate 8 (
     rcases i with _ | i
     neon_bit)
   omega)

set_option maxHeartbeats 8000000 in
theorem unpack_be64 (x : BitVec 64) :
    unpack32 ((be64 x).extractLsb' 0 32) ++ unpack32 ((be64 x).extractLsb' 32 32) =
      Spec.toByte x.toNat 8 := by
  simp only [unpack32, Spec.toByte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (rw [← byte_eq]
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   iterate 8 (
     rcases i with _ | i
     neon_bit)
   omega)

/-- The 96-bit tree field's top four bytes are zero: Rust keeps only 64 bits. -/
theorem toByte_tree (t : BitVec 64) :
    Spec.toByte t.toNat 12 = unpack32 0#32 ++ Spec.toByte t.toNat 8 := by
  have ht := t.isLt
  have hz : ∀ k, 64 ≤ k → t.toNat >>> k = 0 := fun k hk => by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) hk))
  simp only [Spec.toByte, unpack32, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  rw [hz 88 (by decide), hz 80 (by decide), hz 72 (by decide), hz 64 (by decide)]
  rfl

theorem bytesOf_eq (layer : BitVec 32) (tree : BitVec 64) (typ keypair word2 word3 : BitVec 32) :
    bytesOf layer tree typ keypair word2 word3 =
      (toSpec layer tree typ keypair word2 word3).bytes := by
  simp only [bytesOf, toSpec, Spec.Adrs.bytes, unpack32_be32, toByte_tree, List.append_assoc]
  rw [← unpack_be64]
  simp only [List.append_assoc]

/-! ## Memory forms -/

/-- A Rust `Adrs` at `a`. `layer` and `typ` share the 64-bit cell at `a + 8`, which the code
reads with one 64-bit load. -/
abbrev At (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ keypair word2 word3 : BitVec 32) :
    SepProp :=
  (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₆₄ (typ ++ layer)) ∗ ((a + 16#64) ↦₃₂ keypair) ∗
    ((a + 20#64) ↦₃₂ word2) ∗ ((a + 24#64) ↦₃₂ word3)

theorem lo_append (hi lo : BitVec 32) : (hi ++ lo).extractLsb' 0 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi']

theorem hi_append (hi lo : BitVec 32) : (hi ++ lo).extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi']

/-- Eight adjacent 32-bit cells are the bytes of the eight words. -/
theorem cells_eq (p : BitVec 64) (o : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) :
    ((p + BitVec.ofNat 64 o) ↦₃₂ v0) ∗ ((p + BitVec.ofNat 64 (o + 4)) ↦₃₂ v1) ∗
    ((p + BitVec.ofNat 64 (o + 8)) ↦₃₂ v2) ∗ ((p + BitVec.ofNat 64 (o + 12)) ↦₃₂ v3) ∗
    ((p + BitVec.ofNat 64 (o + 16)) ↦₃₂ v4) ∗ ((p + BitVec.ofNat 64 (o + 20)) ↦₃₂ v5) ∗
    ((p + BitVec.ofNat 64 (o + 24)) ↦₃₂ v6) ∗ ((p + BitVec.ofNat 64 (o + 28)) ↦₃₂ v7) =
    ((p + BitVec.ofNat 64 o) ↦ₛ (unpack32 v0 ++ unpack32 v1 ++ unpack32 v2 ++ unpack32 v3 ++
      unpack32 v4 ++ unpack32 v5 ++ unpack32 v6 ++ unpack32 v7)) := by
  simp only [List.append_assoc]
  rw [pointsToBytes_append_off p o (o + 4) _ _ rfl,
    pointsToBytes_append_off p (o + 4) (o + 8) _ _ rfl,
    pointsToBytes_append_off p (o + 8) (o + 12) _ _ rfl,
    pointsToBytes_append_off p (o + 12) (o + 16) _ _ rfl,
    pointsToBytes_append_off p (o + 16) (o + 20) _ _ rfl,
    pointsToBytes_append_off p (o + 20) (o + 24) _ _ rfl,
    pointsToBytes_append_off p (o + 24) (o + 28) _ _ rfl]
  simp only [pointsTo32_eq_pointsToBytes]

end Harness.Adrs
