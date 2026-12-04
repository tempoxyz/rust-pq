/-
Keccak-f[1600] as written in FIPS 202 §3.2 (θ, ρ, π, χ, ι), on 25 lanes indexed x + 5*y.
This file is the specification side of the spike: it imports nothing from the ISA model.
-/

namespace KeccakBin.Ref

abbrev Lanes := List (BitVec 64)

/-- FIPS 202 round constants RC[0..23]. -/
def rc : List (BitVec 64) :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- ρ offsets r[x + 5*y] (FIPS 202 Table 2). -/
def rho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def lane (a : Lanes) (x y : Nat) : BitVec 64 := a.getD (x % 5 + 5 * (y % 5)) 0

def theta (a : Lanes) : Lanes :=
  let c (x : Nat) := lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d (x : Nat) := c (x + 4) ^^^ (c (x + 1)).rotateLeft 1
  List.ofFn (n := 25) fun i => a.getD i 0 ^^^ d (i.val % 5)

/-- ρ then π: B[y, 2x + 3y] = rot(A[x, y], r[x, y]). Output lane (x', y') takes input
    (x, y) = (x' + 3y', x'). -/
def rhoPi (a : Lanes) : Lanes :=
  List.ofFn (n := 25) fun i =>
    let x' := i.val % 5
    let y' := i.val / 5
    let x := (x' + 3 * y') % 5
    let y := x'
    (lane a x y).rotateLeft (rho.getD (x + 5 * y) 0)

def chi (a : Lanes) : Lanes :=
  List.ofFn (n := 25) fun i =>
    let x := i.val % 5
    let y := i.val / 5
    lane a x y ^^^ (~~~(lane a (x + 1) y) &&& lane a (x + 2) y)

def iota (a : Lanes) (r : BitVec 64) : Lanes :=
  List.ofFn (n := 25) fun i => if i.val = 0 then a.getD 0 0 ^^^ r else a.getD i 0

def round (a : Lanes) (r : BitVec 64) : Lanes :=
  iota (chi (rhoPi (theta a))) r

/-- Rounds 0 .. k-1 of Keccak-f[1600]. -/
def rounds (k : Nat) (a : Lanes) : Lanes :=
  (rc.take k).foldl round a

def keccakF (a : Lanes) : Lanes := rounds 24 a

/-! Known-answer test: Keccak-f[1600] of the all-zero state (from the Keccak team's
    `KeccakF-1600-IntermediateValues.txt`). -/
def zeroState : Lanes := List.replicate 25 0

#guard (keccakF zeroState).take 3 ==
  [0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE]

end KeccakBin.Ref
