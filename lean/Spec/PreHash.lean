import Spec.Correctness
import Spec.ShakeWords

/-!
# FIPS 202 Keccak Sponge / SHA-3 / SHAKE128 and FIPS 205 HashSLH-DSA (Algorithms 23 & 25)
-/

namespace Spec.PreHash

/-! ## Generic FIPS 202 Keccak[1600] Sponge and SHAKE128 (§6.1–§6.2) -/

def feedSponge (rate : Nat) (s : Keccak.State × Nat) (b : Byte) : Keccak.State × Nat :=
  let lanes := Keccak.xorByte s.1 s.2 b
  if s.2 + 1 = rate then (Keccak.permute lanes, 0) else (lanes, s.2 + 1)

def finalizeSponge (rate : Nat) (domain : Byte) (s : Keccak.State × Nat) : Keccak.State :=
  Keccak.permute (Keccak.xorByte (Keccak.xorByte s.1 s.2 domain) (rate - 1) 0x80)

def squeezeSponge (rate : Nat) (a : Keccak.State) (pos : Nat) : Nat → Bytes
  | 0 => []
  | n + 1 =>
    let (block, atPos) := if pos = rate then (Keccak.permute a, 0) else (a, pos)
    Keccak.extractByte block atPos :: squeezeSponge rate block (atPos + 1) n

def keccakSponge (rate : Nat) (domain : Byte) (m : Bytes) (length : Nat) : Bytes :=
  let a := finalizeSponge rate domain (m.foldl (feedSponge rate) Keccak.initial)
  squeezeSponge rate a 0 length

@[simp] theorem squeezeSponge_length (rate : Nat) (a : Keccak.State) (pos n : Nat) :
    (squeezeSponge rate a pos n).length = n := by
  induction n generalizing a pos with
  | zero => rfl
  | succ n ih => simp [squeezeSponge, ih]

@[simp] theorem keccakSponge_length (rate : Nat) (domain : Byte) (m : Bytes) (n : Nat) :
    (keccakSponge rate domain m n).length = n := by
  simp [keccakSponge]

def rate128 : Nat := 168

abbrev feed128 (s : Keccak.State × Nat) (b : Byte) : Keccak.State × Nat :=
  feedSponge 168 s b

abbrev finalize128 (s : Keccak.State × Nat) : Keccak.State :=
  finalizeSponge 168 0x1f s

abbrev squeeze128 (a : Keccak.State) (pos : Nat) (n : Nat) : Bytes :=
  squeezeSponge 168 a pos n

def shake128 (m : Bytes) (length : Nat) : Bytes :=
  keccakSponge 168 0x1f m length

@[simp] theorem squeeze128_length (a : Keccak.State) (pos n : Nat) :
    (squeeze128 a pos n).length = n :=
  squeezeSponge_length 168 a pos n

@[simp] theorem shake128_length (m : Bytes) (n : Nat) : (shake128 m n).length = n := by
  simp [shake128]

private theorem feedWithinSponge (rate : Nat) (a : Keccak.State) (lane k : Nat) (input : Bytes)
    (valid : lane < a.size) (bounded : k + input.length ≤ 8)
    (within : 8 * lane + k + input.length < rate) :
    input.foldl (feedSponge rate) (a, 8 * lane + k) =
      (a.setIfInBounds lane (a[lane]! ^^^ Keccak.laneBytes k input),
       8 * lane + k + input.length) := by
  induction input generalizing a k with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero, Keccak.laneBytes]
    congr 1
    apply Array.ext <;> simp_all [Array.getElem_setIfInBounds, getElem!_pos]
  | cons b bs ih =>
    simp only [List.length_cons] at bounded within ⊢
    have bytePos : k < 8 := by omega
    have idx : (8 * lane + k) / 8 = lane := by omega
    have offset : (8 * lane + k) % 8 = k := by omega
    have hne : 8 * lane + k + 1 ≠ rate := by omega
    simp only [List.foldl_cons, feedSponge, Keccak.xorByte, idx, offset, hne, ↓reduceIte]
    rw [show 8 * lane + k + 1 = 8 * lane + (k + 1) by omega,
      ih _ _ (by simpa) (by omega) (by omega)]
    congr 1
    · apply Array.ext
      · simp
      · intro j hj hj'
        by_cases same : lane = j
        · subst j
          simp (disch := simp_all) [getElem!_pos, Keccak.laneBytes, BitVec.xor_assoc]
        · simp (disch := simp_all)
    · omega

private theorem laneBytes_append (k : Nat) (xs ys : Bytes) :
    Keccak.laneBytes k (xs ++ ys) =
      Keccak.laneBytes k xs ^^^ Keccak.laneBytes (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [Keccak.laneBytes]
  | cons b xs ih =>
    simp [Keccak.laneBytes, ih, BitVec.xor_assoc, Nat.add_assoc, Nat.add_comm]

theorem feedWordSponge (rate : Nat) (hmod : rate % 8 = 0) (_hpos : 0 < rate)
    (a : Keccak.State) (lane : Nat) (input : Bytes) (eight : input.length = 8)
    (valid : lane < a.size) (hrate : lane < rate / 8) :
    input.foldl (feedSponge rate) (a, 8 * lane) =
      let next := a.setIfInBounds lane (a[lane]! ^^^ Keccak.laneBytes 0 input)
      if 8 * lane + 8 = rate then (Keccak.permute next, 0) else (next, 8 * lane + 8) := by
  by_cases last : 8 * lane + 8 = rate
  · obtain ⟨initBytes, b, rfl⟩ : ∃ l b, input = l ++ [b] := by
      induction input using List.reverseRecOn with
      | nil => simp at eight
      | append_singleton l b _ => exact ⟨l, b, rfl⟩
    have seven : initBytes.length = 7 := by simpa using eight
    rw [List.foldl_append]
    rw [show 8 * lane = 8 * lane + 0 by omega,
      feedWithinSponge rate a lane 0 initBytes valid (by omega) (by omega)]
    have hidx : (8 * lane + 7) / 8 = lane := by omega
    have hoff : (8 * lane + 7) % 8 = 7 := by omega
    have hstep : 8 * lane + 7 + 1 = rate := by omega
    simp only [seven, List.foldl_cons, List.foldl_nil, feedSponge, Keccak.xorByte,
      Nat.add_zero, hidx, hoff, hstep, ↓reduceIte]
    simp only [laneBytes_append, seven, Keccak.laneBytes, Nat.zero_add]
    congr 2
    apply Array.ext
    · simp
    · intro j hj hj'
      by_cases eq : j = lane
      · subst j
        simp (disch := simp_all) [getElem!_pos, BitVec.xor_assoc]
      · simp (disch := simp_all) [Array.getElem_setIfInBounds, Ne.symm eq]
  · simp only [last, ↓reduceIte]
    have hlt : 8 * lane + 0 + input.length < rate := by omega
    simpa [eight] using feedWithinSponge rate a lane 0 input valid (by omega) hlt

theorem feedWord128 (a : Keccak.State) (lane : Nat) (input : Bytes) (eight : input.length = 8)
    (valid : lane < a.size) (rate : lane < 21) :
    input.foldl feed128 (a, 8 * lane) =
      let next := a.setIfInBounds lane (a[lane]! ^^^ Keccak.laneBytes 0 input)
      if lane = 20 then (Keccak.permute next, 0) else (next, 8 * lane + 8) := by
  have h := feedWordSponge 168 (by decide) (by decide) a lane input eight valid rate
  have hiff : (8 * lane + 8 = 168) ↔ (lane = 20) := by omega
  simpa [feed128, hiff] using h

/-! ## FIPS 180-4 SHA-224, SHA-384, SHA-512/224, SHA-512/256 -/

def h0Sha224 : List SHA256.Word :=
  [0xc1059ed8#32, 0x367cd507#32, 0x3070dd17#32, 0xf70e5939#32,
   0xffc00b31#32, 0x68581511#32, 0x64f98fa7#32, 0xbefa4fa4#32]

def h0Sha384 : List SHA512.Word :=
  [0xcbbb9d5dc1059ed8#64, 0x629a292a367cd507#64, 0x9159015a3070dd17#64, 0x152fecd8f70e5939#64,
   0x67332667ffc00b31#64, 0x8eb44a8768581511#64, 0xdb0c2e0d64f98fa7#64, 0x47b5481dbefa4fa4#64]

def h0Sha512_224 : List SHA512.Word :=
  [0x8c3d37c819544da2#64, 0x73e1996689dcd4d6#64, 0x1dfab7ae32ff9c82#64, 0x679dd514582f9fcf#64,
   0x0f6d2b697bd44da8#64, 0x77e36f7304c48942#64, 0x3f9d85a86a1d36c8#64, 0x1112e6ad91d692a1#64]

def h0Sha512_256 : List SHA512.Word :=
  [0x22312194fc2bf72c#64, 0x9f555fa3c84c64c2#64, 0x2393b86b6f53b151#64, 0x963877195940eabd#64,
   0x96283ee2a88effe3#64, 0xbe5e1e2553863992#64, 0x2b0199fc2c85b8aa#64, 0x0eb72ddc81c52ca2#64]

def sha256With (iv : List SHA256.Word) (m : Bytes) : Bytes :=
  let p := SHA256.pad m
  let st := (List.range (p.length / 64)).foldl (fun st k => SHA256.compress st (SHA256.blockAt p k)) iv
  st.flatMap fun w => toByte w.toNat 4

def sha512With (iv : List SHA512.Word) (m : Bytes) : Bytes :=
  let p := SHA512.pad m
  let st := (List.range (p.length / 128)).foldl (fun st k => SHA512.compress st (SHA512.blockAt p k)) iv
  st.flatMap fun w => toByte w.toNat 8

private theorem foldl_compress256_length (p : Bytes) (ks : List Nat) (st : List SHA256.Word)
    (h : st.length = 8) :
    (ks.foldl (fun s k => SHA256.compress s (SHA256.blockAt p k)) st).length = 8 := by
  induction ks generalizing st with
  | nil => exact h
  | cons _ ks ih => exact ih _ (by simp [SHA256.compress])

private theorem foldl_compress512_length (p : Bytes) (ks : List Nat) (st : List SHA512.Word)
    (h : st.length = 8) :
    (ks.foldl (fun s k => SHA512.compress s (SHA512.blockAt p k)) st).length = 8 := by
  induction ks generalizing st with
  | nil => exact h
  | cons _ ks ih => exact ih _ (by simp [SHA512.compress])

theorem sha256With_length (iv : List SHA256.Word) (h : iv.length = 8) (m : Bytes) :
    (sha256With iv m).length = 32 := by
  unfold sha256With
  have hst := foldl_compress256_length (SHA256.pad m) (List.range ((SHA256.pad m).length / 64)) iv h
  rw [List.length_flatMap]
  have hmap : List.map (fun w : SHA256.Word => (toByte w.toNat 4).length)
      ((List.range ((SHA256.pad m).length / 64)).foldl
        (fun st k => SHA256.compress st (SHA256.blockAt (SHA256.pad m) k)) iv) =
      List.replicate 8 4 := by
    apply List.ext_getElem
    · simp [hst]
    · intro i hi _; rw [List.getElem_replicate]; simp [toByte]
  rw [hmap]; rfl

theorem sha512With_length (iv : List SHA512.Word) (h : iv.length = 8) (m : Bytes) :
    (sha512With iv m).length = 64 := by
  unfold sha512With
  have hst := foldl_compress512_length (SHA512.pad m) (List.range ((SHA512.pad m).length / 128)) iv h
  rw [List.length_flatMap]
  have hmap : List.map (fun w : SHA512.Word => (toByte w.toNat 8).length)
      ((List.range ((SHA512.pad m).length / 128)).foldl
        (fun st k => SHA512.compress st (SHA512.blockAt (SHA512.pad m) k)) iv) =
      List.replicate 8 8 := by
    apply List.ext_getElem
    · simp [hst]
    · intro i hi _; rw [List.getElem_replicate]; simp [toByte]
  rw [hmap]; rfl

/-! ## FIPS 205 HashSLH-DSA (§10.2.2, §10.3.2, Algorithms 23 & 25) -/

set_option linter.dupNamespace false

inductive PreHash where
  | sha224
  | sha256
  | sha384
  | sha512
  | sha512_224
  | sha512_256
  | sha3_224
  | sha3_256
  | sha3_384
  | sha3_512
  | shake128
  | shake256
deriving Repr, DecidableEq

def PreHash.oid : PreHash → Bytes
  | .sha256     => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01]
  | .sha384     => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02]
  | .sha512     => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03]
  | .sha224     => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x04]
  | .sha512_224 => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x05]
  | .sha512_256 => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x06]
  | .sha3_224   => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x07]
  | .sha3_256   => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x08]
  | .sha3_384   => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x09]
  | .sha3_512   => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0a]
  | .shake128   => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0b]
  | .shake256   => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0c]

def PreHash.digestLen : PreHash → Nat
  | .sha224 | .sha512_224 | .sha3_224 => 28
  | .sha256 | .sha512_256 | .sha3_256 | .shake128 => 32
  | .sha384 | .sha3_384 => 48
  | .sha512 | .sha3_512 | .shake256 => 64

@[simp] theorem PreHash.oid_length (ph : PreHash) : ph.oid.length = 11 := by
  cases ph <;> rfl

def prehashDigest (ph : PreHash) (m : Bytes) : Bytes :=
  match ph with
  | .sha224     => (sha256With h0Sha224 m).take 28
  | .sha256     => Spec.sha256 m
  | .sha384     => (sha512With h0Sha384 m).take 48
  | .sha512     => Spec.sha512 m
  | .sha512_224 => (sha512With h0Sha512_224 m).take 28
  | .sha512_256 => (sha512With h0Sha512_256 m).take 32
  | .sha3_224   => keccakSponge 144 0x06 m 28
  | .sha3_256   => keccakSponge 136 0x06 m 32
  | .sha3_384   => keccakSponge 104 0x06 m 48
  | .sha3_512   => keccakSponge 72 0x06 m 64
  | .shake128   => shake128 m 32
  | .shake256   => Spec.shake256 m 64

@[simp] theorem prehashDigest_length (ph : PreHash) (m : Bytes) :
    (prehashDigest ph m).length = ph.digestLen := by
  cases ph <;> simp [prehashDigest, PreHash.digestLen, sha256_length, sha512_length,
    sha256With_length h0Sha224 rfl, sha512With_length h0Sha384 rfl, sha512With_length h0Sha512_224 rfl, sha512With_length h0Sha512_256 rfl]

def prehashFrame (ctx : Bytes) (ph : PreHash) (phm : Bytes) : Bytes :=
  toByte 1 1 ++ toByte ctx.length 1 ++ ctx ++ ph.oid ++ phm

theorem prehashFrame_eq_cons (ctx : Bytes) (ph : PreHash) (phm : Bytes) :
    prehashFrame ctx ph phm =
      [1#8, BitVec.ofNat 8 ctx.length] ++ ctx ++ ph.oid ++ phm := by
  rfl

def hashSlhSignPrehashed (p : Params) (phm ctx : Bytes) (ph : PreHash)
    (sk addrnd : Bytes) : Option Bytes :=
  if ctx.length > 255 ∨ phm.length ≠ ph.digestLen then none
  else some (slhSignInternal p (prehashFrame ctx ph phm) sk addrnd)

def hashSlhVerifyPrehashed (p : Params) (phm sig ctx : Bytes) (ph : PreHash)
    (pk : Bytes) : Bool :=
  if ctx.length > 255 ∨ phm.length ≠ ph.digestLen then false
  else slhVerifyInternal p (prehashFrame ctx ph phm) sig pk

def hashSlhSign (p : Params) (m ctx : Bytes) (ph : PreHash)
    (sk addrnd : Bytes) : Option Bytes :=
  if ctx.length > 255 then none
  else hashSlhSignPrehashed p (prehashDigest ph m) ctx ph sk addrnd

def hashSlhVerify (p : Params) (m sig ctx : Bytes) (ph : PreHash)
    (pk : Bytes) : Bool :=
  if ctx.length > 255 then false
  else hashSlhVerifyPrehashed p (prehashDigest ph m) sig ctx ph pk

theorem shake_128s_valid : shake_128s.Valid := by constructor <;> decide
theorem shake_128f_valid : shake_128f.Valid := by constructor <;> decide
theorem shake_192s_valid : shake_192s.Valid := by constructor <;> decide
theorem shake_192f_valid : shake_192f.Valid := by constructor <;> decide
theorem shake_256s_valid : shake_256s.Valid := by constructor <;> decide
theorem shake_256f_valid : shake_256f.Valid := by constructor <;> decide

theorem hashSlh_complete_prehashed (p : Params) (hv : p.Valid) (phm ctx sk addrnd : Bytes)
    (ph : PreHash) (hc : ctx.length ≤ 255) (hd : phm.length = ph.digestLen) (hk : KeyOk p sk) :
    ∃ sig, hashSlhSignPrehashed p phm ctx ph sk addrnd = some sig ∧
      hashSlhVerifyPrehashed p phm sig ctx ph (skPk p sk) = true := by
  have hok : ¬ (ctx.length > 255 ∨ phm.length ≠ ph.digestLen) := by omega
  refine ⟨slhSignInternal p (prehashFrame ctx ph phm) sk addrnd, ?_, ?_⟩
  · simp [hashSlhSignPrehashed, hok]
  · simp only [hashSlhVerifyPrehashed, hok, ↓reduceIte]
    exact slh_complete_internal p hv _ _ _ hk

theorem hashSlh_complete (p : Params) (hv : p.Valid) (m ctx sk addrnd : Bytes)
    (ph : PreHash) (hc : ctx.length ≤ 255) (hk : KeyOk p sk) :
    ∃ sig, hashSlhSign p m ctx ph sk addrnd = some sig ∧
      hashSlhVerify p m sig ctx ph (skPk p sk) = true := by
  have hc' : ¬ ctx.length > 255 := by omega
  obtain ⟨sig, hsign, hver⟩ := hashSlh_complete_prehashed p hv (prehashDigest ph m) ctx sk addrnd ph
    hc (prehashDigest_length ph m) hk
  exact ⟨sig, by simp [hashSlhSign, hc', hsign], by simp [hashSlhVerify, hc', hver]⟩

theorem hashSlhSign_ctx_gt_255 (p : Params) (m ctx sk addrnd : Bytes) (ph : PreHash)
    (hc : ctx.length > 255) :
    hashSlhSign p m ctx ph sk addrnd = none := by
  simp [hashSlhSign, hc]

theorem hashSlhVerify_ctx_gt_255 (p : Params) (m sig ctx pk : Bytes) (ph : PreHash)
    (hc : ctx.length > 255) :
    hashSlhVerify p m sig ctx ph pk = false := by
  simp [hashSlhVerify, hc]

theorem hashSlhSignPrehashed_bad_len (p : Params) (phm ctx sk addrnd : Bytes) (ph : PreHash)
    (h : ctx.length > 255 ∨ phm.length ≠ ph.digestLen) :
    hashSlhSignPrehashed p phm ctx ph sk addrnd = none := by
  simp [hashSlhSignPrehashed, h]

theorem hashSlhVerifyPrehashed_bad_len (p : Params) (phm sig ctx pk : Bytes) (ph : PreHash)
    (h : ctx.length > 255 ∨ phm.length ≠ ph.digestLen) :
    hashSlhVerifyPrehashed p phm sig ctx ph pk = false := by
  simp [hashSlhVerifyPrehashed, h]

end Spec.PreHash
