/- Linux little-endian native.c trace reader shared by the two toolchains.
The runner verifies the complete site/iteration inventory before invoking us. -/
namespace Cosim

def arenaSize : Nat := 1024
def registerBytes : Nat := 98 * 8
def snapshotBytes : Nat := registerBytes + arenaSize
def recordBytes : Nat := 32 + 2 * snapshotBytes

def get64 (b : ByteArray) (off : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [0:8] do
    x := x ||| (b[off + i]!.toNat <<< (8 * i))
  return x

structure Snapshot where
  x : Nat → BitVec 64
  sp : BitVec 64
  pc : BitVec 64
  nzcv : Bool × Bool × Bool × Bool
  q : Nat → BitVec 128
  mem : BitVec 64 → BitVec 8

def load (b : ByteArray) (off : Nat) (base : BitVec 64) : Snapshot :=
  let word := fun i => get64 b (off + 8*i)
  let f := word 33
  { x := fun i => BitVec.ofNat 64 (word i)
    sp := BitVec.ofNat 64 (word 31)
    pc := BitVec.ofNat 64 (word 32)
    nzcv := (f.testBit 3, f.testBit 2, f.testBit 1, f.testBit 0)
    q := fun i => BitVec.ofNat 128 (word (34 + 2*i) ||| (word (35 + 2*i) <<< 64))
    mem := fun a =>
      let i := (a - base).toNat
      if i < arenaSize then BitVec.ofNat 8 b[off + registerBytes + i]!.toNat else 0#8 }

def mismatch (base : BitVec 64) (model native : Snapshot) : Option String := Id.run do
  if model.pc != native.pc then return some s!"PC {model.pc.toHex} vs {native.pc.toHex}"
  if model.sp != native.sp then return some s!"SP {model.sp.toHex} vs {native.sp.toHex}"
  if model.nzcv != native.nzcv then return some s!"NZCV {model.nzcv} vs {native.nzcv}"
  for i in [0:31] do
    if model.x i != native.x i then
      return some s!"X{i} {(model.x i).toHex} vs {(native.x i).toHex}"
  for i in [0:32] do
    if model.q i != native.q i then
      return some s!"Q{i} {(model.q i).toHex} vs {(native.q i).toHex}"
  for i in [0:arenaSize] do
    let a := base + BitVec.ofNat 64 i
    if model.mem a != native.mem a then
      return some s!"memory+{i} {(model.mem a).toHex} vs {(native.mem a).toHex}"
  return none

abbrev Check := BitVec 32 → BitVec 64 → Snapshot → Snapshot → Except String Unit

def verify (name : String) (args : List String) (check : Check) : IO UInt32 := do
  let [path, count] := args | throw (IO.userError "expected trace file and record count")
  let b ← IO.FS.readBinFile path
  unless count.toNat! > 0 && b.size == count.toNat! * recordBytes do
    throw (IO.userError s!"invalid trace size: {b.size}")
  for i in [0:count.toNat!] do
    let off := i * recordBytes
    let site := BitVec.ofNat 64 (get64 b off)
    let n := get64 b (off+8)
    let w := BitVec.ofNat 32 (get64 b (off+16))
    let base := BitVec.ofNat 64 (get64 b (off+24))
    let pre := load b (off+32) base
    let post := load b (off+32+snapshotBytes) base
    if let .error err := check w base pre post then
      IO.eprintln s!"MISMATCH {name} site=0x{site.toHex} word=0x{w.toHex} case={n}: {err}"
      return 1
  IO.println s!"{name}: {count} native records agree"
  return 0

end Cosim
