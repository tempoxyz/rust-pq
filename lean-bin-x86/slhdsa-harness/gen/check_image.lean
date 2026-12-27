/- Executable regression test only. Compare the *Lean* image to the ELF
and use Janus to check every instruction boundary, even in cold blocks. -/
import HarnessX86.Image

open Janus.Amd64 HarnessX86.Process

def slice (elf : ByteArray) (off n : Nat) : List Nat :=
  (elf.extract off (off+n)).data.toList.map (·.toNat)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one ELF path")
  let elf ← IO.FS.readBinFile file
  let shoff := (slice elf 40 8).foldr (fun b a => b+256*a) 0
  unless header (BitVec.ofNat 64 shoff) ++ jumps ++ roTail == slice elf 0 0x34ec &&
      got == slice elf 0x25da0 16 do
    throw (IO.userError "read-only load or GOT differs from ELF")
  let mut pc := entry
  let mut count := 0
  for seg in image.segments.mergeSort (fun a b => a.base ≤ b.base) do
    unless seg.base == pc && !seg.bytes.isEmpty &&
        seg.bytes == slice elf (pc-0x201000) seg.bytes.length do
      throw (IO.userError s!"bad RX partition at {pc}: {seg.name}")
    let mut remaining := seg.bytes
    for _ in [:seg.bytes.length] do
      if remaining.isEmpty then break
      let some (_, n) := decode (remaining.take 15)
        | throw (IO.userError s!"unsupported or split instruction at {pc}")
      unless n > 0 && n ≤ 15 && n ≤ remaining.length do
        throw (IO.userError s!"bad instruction length at {pc}")
      remaining := remaining.drop n
      pc := pc + n
      count := count + 1
  unless pc == 0x226d9d && image.stubs.isEmpty && image.contracts.isEmpty do
    throw (IO.userError "incomplete executable mapping or external calls")
  IO.println s!"{pc-entry} RX bytes, {count} Janus instructions, {image.segments.length} segments"
