import Harness.Sha2.SeedCtx32Spec
import Harness.Shake.Adrs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Kg32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/-- A Rust `Adrs` at `a`: `tree: u64` at 0, then the `u32`s `layer` (8), `typ` (12),
`keypair` (16), `word2` (20), `word3` (24). -/
abbrev Ad (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    SepProp :=
  (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 16#64) ↦₃₂ kp) ∗
    ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3)

/-- `ADRSc` (22 bytes) of the Rust fields. -/
def adc (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) : List (BitVec 8) :=
  (Harness.Adrs.toSpec layer tree typ kp w2 w3).compress

def trunc32 (st : List (BitVec 32)) : List (BitVec 8) := (SF256.digest st).take 32

/-- The SHA-512 block for H after the 128-byte seed block. -/
def pairBlk (ac l r : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ l ++ r ++ [0x80#8] ++ List.replicate 39 0#8 ++ [0x06#8, 0xb0#8]

/-- One SHA-256 block after the 64-byte seed block (F and PRF). -/
def shortBlk (ac m : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ m ++ [0x80#8] ++ List.replicate 7 0#8 ++ [0x03#8, 0xb0#8]

/-- One step of `chain_blocks_portable::<32>`: write `t` big-endian into bytes 18..22, then
replace bytes 22..54 by `Trunc_32` of the compression of the block from `st`. -/
def cstep (st : List (BitVec 32)) (blk : List (BitVec 8)) (t : Nat) : List (BitVec 8) :=
  let b := blk.take 18 ++ Spec.toByte t 4 ++ blk.drop 22
  b.take 22 ++ trunc32 (Spec.SHA256.compress st b) ++ b.drop 54

/-- Steps `s, …, e - 1` on one block. -/
def citer (st : List (BitVec 32)) (blk : List (BitVec 8)) (s e : Nat) : List (BitVec 8) :=
  (List.range (e - s)).foldl (fun b j => cstep st b (s + j)) blk

/-- The `n` blocks of `bs` after `chain_blocks_portable::<32>(st, bs, start, end)`. -/
def chainOut (st : List (BitVec 32)) (bs : List (BitVec 8)) (startL endL : List (BitVec 32))
    (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap fun i =>
    citer st (Spec.SHA256.blockAt bs i) (startL.getD i 0#32).toNat (endL.getD i 0#32).toNat

/-- The message of `T_67` after the first block: `ADRSc ‖ v_0 ‖ … ‖ v_66`, `v_i` the bytes
22..54 of block `i`. -/
def valsMsg (ac bs : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ (List.range 67).flatMap fun i => ((Spec.SHA256.blockAt bs i).drop 22).take 32

theorem toByte_zero (n : Nat) : Spec.toByte 0 n = List.replicate n 0#8 := by
  simp only [Spec.toByte, Nat.zero_shiftRight]
  rw [List.map_const', List.length_range]

theorem toByte_length (x n : Nat) : (Spec.toByte x n).length = n := by
  simp [Spec.toByte]

theorem trunc32_length (st : List (BitVec 32)) (h : st.length = 8) : (trunc32 st).length = 32 := by
  simp [trunc32, digest, toByte_length, List.map_const', h]

theorem compress_length (st : List (BitVec 32)) (b : List (BitVec 8)) :
    (Spec.SHA256.compress st b).length = 8 := by
  simp [Spec.SHA256.compress]

theorem adrs_compress_length (a : Spec.Adrs) : a.compress.length = 22 := by
  simp [Spec.Adrs.compress, Spec.Adrs.bytes, toByte_length]

theorem adc_length (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    (adc layer tree typ kp w2 w3).length = 22 := adrs_compress_length _


end Harness.Sha2.Kg32
