import Harness.Sha2.Kg32Base
import Harness.Sha2.KgWide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Kg32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.Kg16 (sha256_seed sha256From_one drop_len_append)
open Harness.Sha2.KgWide (sha512_seed sha512From_one)

def truncH (st : List (BitVec 64)) := (SF.digest st).take 32

theorem truncH_length (st : List (BitVec 64)) (h : st.length = 8) : (truncH st).length = 32 := by
  simp [truncH, SF.digest, toByte_length, List.map_const',h]

theorem padFrom_short (ac m : List (BitVec 8)) (hac : ac.length = 22) (hm : m.length = 32) :
    padFrom 64 (ac ++ m) = shortBlk ac m := by
  simp only [padFrom, shortBlk, List.length_append, hac, hm, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceSub]
  rw [show Spec.toByte (8 * 118) 8 = List.replicate 6 0#8 ++ [0x03#8, 0xb0#8] by decide,
    show List.replicate 7 (0#8) = List.replicate 1 0#8 ++ List.replicate 6 0#8 by decide]
  simp only [List.append_assoc]

theorem padFrom_pair (ac l r : List (BitVec 8)) (hac : ac.length = 22) (hl : l.length = 32)
    (hr : r.length = 32) :
    SF.padFrom 128 (ac ++ l ++ r) = pairBlk ac l r := by
  simp only [SF.padFrom, pairBlk, List.length_append, hac, hl, hr, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceSub]
  rw [show Spec.toByte (8 * 214) 16 = List.replicate 14 0#8 ++ [0x06#8, 0xb0#8] by decide,
    show List.replicate 39 (0#8) = List.replicate 25 0#8 ++ List.replicate 14 0#8 by decide]
  simp only [List.append_assoc]

theorem shortBlk_length (ac m : List (BitVec 8)) (hac : ac.length = 22) (hm : m.length = 32) :
    (shortBlk ac m).length = 64 := by
  simp [shortBlk, hac, hm]

theorem pairBlk_length (ac l r : List (BitVec 8)) (hac : ac.length = 22) (hl : l.length = 32)
    (hr : r.length = 32) : (pairBlk ac l r).length = 128 := by
  simp [pairBlk, hac, hl, hr]

theorem seed_prefix (pk x : List (BitVec 8)) (hpk : pk.length = 32) :
    Spec.sha256 (pk ++ Spec.toByte 0 (64 - 32) ++ x) = sha256From (seedSt pk) 64 x := by
  rw [toByte_zero, List.append_assoc]
  rw [← List.append_assoc pk]
  exact sha256_seed _ x (by simp [hpk])

/-- `F`/`PRF` for SHA2 with `n = 32`: one short block from the seed state. -/
theorem sha2_short (pk : List (BitVec 8)) (a : Spec.Adrs) (m : List (BitVec 8))
    (hpk : pk.length = 32) (hm : m.length = 32) :
    (Spec.sha256 (pk ++ Spec.toByte 0 (64 - 32) ++ a.compress ++ m)).take 32 =
      trunc32 (Spec.SHA256.compress (seedSt pk) (shortBlk a.compress m)) := by
  have hac := adrs_compress_length a
  rw [List.append_assoc _ a.compress, seed_prefix _ _ hpk,
    sha256From_one _ _ _ (by rw [padFrom_short _ _ hac hm]; exact shortBlk_length _ _ hac hm),
    padFrom_short _ _ hac hm]
  rfl

theorem F_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (pk : List (BitVec 8))
    (a : Spec.Adrs) (m : List (BitVec 8)) (hpk : pk.length = 32) (hm : m.length = 32) :
    Spec.F p pk a m = trunc32 (Spec.SHA256.compress (seedSt pk) (shortBlk a.compress m)) := by
  simp only [Spec.F, hf, hn]
  exact sha2_short pk a m hpk hm

theorem PRF_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (pk sk : List (BitVec 8))
    (a : Spec.Adrs) (hpk : pk.length = 32) (hsk : sk.length = 32) :
    Spec.PRF p pk sk a = trunc32 (Spec.SHA256.compress (seedSt pk) (shortBlk a.compress sk)) := by
  simp only [Spec.PRF, hf, hn]
  exact sha2_short pk a sk hpk hsk

theorem seed_prefix512 (pk x : List (BitVec 8)) (hpk : pk.length = 32) :
    Spec.sha512 (pk ++ Spec.toByte 0 (128 - 32) ++ x) = SF.sha512From (seedSt512 pk) 128 x := by
  rw [toByte_zero, List.append_assoc]
  rw [← List.append_assoc pk]
  exact sha512_seed _ x (by simp [hpk])

theorem H_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (pk : List (BitVec 8))
    (a : Spec.Adrs) (l r : List (BitVec 8)) (hpk : pk.length = 32) (hl : l.length = 32)
    (hr : r.length = 32) :
    Spec.H p pk a (l ++ r) =
      truncH (Spec.SHA512.compress (seedSt512 pk) (pairBlk a.compress l r)) := by
  simp only [Spec.H, hf, hn, Nat.reduceEqDiff, ite_false]
  have hac := adrs_compress_length a
  rw [List.append_assoc _ a.compress, seed_prefix512 _ _ hpk, ← List.append_assoc,
    sha512From_one _ _ _ (by rw [padFrom_pair _ _ _ hac hl hr]; exact pairBlk_length _ _ _ hac hl hr),
    padFrom_pair _ _ _ hac hl hr]
  rfl

theorem T_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (pk : List (BitVec 8))
    (a : Spec.Adrs) (m : List (BitVec 8)) (hpk : pk.length = 32) :
    Spec.T p pk a m = (SF.sha512From (seedSt512 pk) 128 (a.compress ++ m)).take 32 := by
  simp only [Spec.T, hf, hn, Nat.reduceEqDiff, ite_false]
  rw [List.append_assoc _ a.compress, seed_prefix512 _ _ hpk]

/-! ## The compressed address -/

/-- The first 18 bytes of `ADRSc`: everything but the hash address. -/
def ac18 (a : Spec.Adrs) : List (BitVec 8) := a.compress.take 18

theorem compress_eq (a : Spec.Adrs) : a.compress = ac18 a ++ Spec.toByte a.word3 4 := by
  simp only [ac18, Spec.Adrs.compress, Spec.Adrs.bytes, Spec.toByte, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  simp

theorem ac18_word3 (a : Spec.Adrs) (t : Nat) : ac18 { a with word3 := t } = ac18 a := by
  simp only [ac18, Spec.Adrs.compress, Spec.Adrs.bytes, Spec.toByte, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  simp

theorem ac18_length (a : Spec.Adrs) : (ac18 a).length = 18 := by
  simp [ac18, adrs_compress_length]

/-- One `chain_blocks_portable` step on a short block is one `F`-style compression with the
hash address set to `t`. -/
theorem cstep_short (st : List (BitVec 32)) (a : Spec.Adrs) (m : List (BitVec 8)) (t : Nat)
    (hm : m.length = 32) :
    cstep st (shortBlk a.compress m) t =
      shortBlk { a with word3 := t }.compress
        (trunc32 (Spec.SHA256.compress st (shortBlk { a with word3 := t }.compress m))) := by
  have h18 := ac18_length a
  have h4 := toByte_length a.word3 4
  have hb : (shortBlk a.compress m).take 18 ++ Spec.toByte t 4 ++ (shortBlk a.compress m).drop 22 =
      shortBlk { a with word3 := t }.compress m := by
    have e : shortBlk a.compress m = ac18 a ++ (Spec.toByte a.word3 4 ++ (m ++ ([0x80#8] ++
        (List.replicate 7 0#8 ++ [0x03#8, 0xb0#8])))) := by
      simp only [shortBlk, compress_eq, List.append_assoc]
    rw [e, List.take_left' h18, show (22 : Nat) = 18 + 4 from rfl, drop_len_append _ _ _ _ h18,
      show (4 : Nat) = 4 + 0 from rfl, drop_len_append _ _ _ _ h4, List.drop_zero]
    simp only [shortBlk, compress_eq (Spec.Adrs.mk _ _ _ _ _ _), ac18_word3, List.append_assoc]
  simp only [cstep]
  rw [hb]
  have hac := adrs_compress_length { a with word3 := t }
  have e2 : ∀ x : List (BitVec 8), shortBlk { a with word3 := t }.compress x =
      { a with word3 := t }.compress ++ (x ++ ([0x80#8] ++
        (List.replicate 7 0#8 ++ [0x03#8, 0xb0#8]))) := by
    intro x; simp only [shortBlk, List.append_assoc]
  rw [e2 m, List.take_left' hac, show (54 : Nat) = 22 + 32 from rfl, drop_len_append _ _ _ _ hac,
    show (32 : Nat) = 32 + 0 from rfl, drop_len_append _ _ _ _ hm, List.drop_zero, e2]
  simp only [List.append_assoc]


end Harness.Sha2.Kg32
