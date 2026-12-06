import Armwide.NativeWots
open Aeneas Aeneas.Std Result ControlFlow Error
namespace slhdsa.Armwide.Public.Dispatcher

class Cpu where
  wide : Bool

def sha256.arm_wide.available [cpu : Cpu] : Result Bool := ok cpu.wide

section
variable [Cpu]
@[rust_loop_body]
def wots.wots_sign_loop0.body
  (N : Std.Usize) (len : Std.Usize)
  (blocks : Array (Array Std.U8 64#usize) 67#usize)
  (sig : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) (alloc.vec.Vec
    Std.U8))
  := do
  if i < len
  then
    let s ← lift (Array.to_slice blocks)
    let sig1 ← wots.push_chain_value N sig s i
    let i1 ← i + 1#usize
    ok (cont (sig1, i1))
  else ok (done sig)

@[rust_loop]
def wots.wots_sign_loop0
  (N : Std.Usize) (len : Std.Usize)
  (blocks : Array (Array Std.U8 64#usize) 67#usize)
  (sig : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (sig1, i1) => wots.wots_sign_loop0.body N len blocks sig1 i1)
    (sig, i)

@[rust_loop_body]
def wots.wots_sign_loop1.body
  (N : Std.Usize) (len : Std.Usize)
  (blocks : Array (Array Std.U8 64#usize) 67#usize)
  (sig : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) (alloc.vec.Vec
    Std.U8))
  := do
  if i < len
  then
    let s ← lift (Array.to_slice blocks)
    let sig1 ← wots.push_chain_value N sig s i
    let i1 ← i + 1#usize
    ok (cont (sig1, i1))
  else ok (done sig)

@[rust_loop]
def wots.wots_sign_loop1
  (N : Std.Usize) (len : Std.Usize)
  (blocks : Array (Array Std.U8 64#usize) 67#usize)
  (sig : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (sig1, i1) => wots.wots_sign_loop1.body N len blocks sig1 i1)
    (sig, i)

def wots.wots_sign
  {N : Std.Usize} (m : Array Std.U8 N) (sk_seed : Array Std.U8 N)
  (seed : hash.Seed N) (adrs : address.Adrs) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ←
    match N.val with
    | 16 => ok true
    | 24 => ok true
    | 32 => ok true
    | _ => ok false
  if b
  then
    let b1 ← sha256.arm_wide.available
    if b1
    then wots.arm.sign m sk_seed seed adrs
    else
      let i ← 2#usize * N
      let len ← i + params.LEN2
      let msg ← wots.wots_digits m
      let blocks ← wots.sk_blocks sk_seed seed adrs
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
          Std.U8 64#usize)) s { start := 0#usize, «end» := len }
      let (s1, expect_back) ←
        core.option.Option.expect_mut o (toStr "len <= LEN_MAX")
      let a := Array.repeat 67#usize 0#u32
      let s2 ← lift (Array.to_slice a)
      let s3 := alloc.vec.Vec.deref msg
      let s4 ← hash.chain_blocks N seed.state s1 s2 s3
      let o1 := expect_back s4
      let s5 := get_mut_back o1
      let a1 := to_slice_mut_back s5
      wots.wots_sign_loop0 N len a1 (alloc.vec.Vec.new Std.U8) 0#usize
  else
    let i ← 2#usize * N
    let len ← i + params.LEN2
    let msg ← wots.wots_digits m
    let blocks ← wots.sk_blocks sk_seed seed adrs
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
    let (o, get_mut_back) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 64#usize)) s { start := 0#usize, «end» := len }
    let (s1, expect_back) ←
      core.option.Option.expect_mut o (toStr "len <= LEN_MAX")
    let a := Array.repeat 67#usize 0#u32
    let s2 ← lift (Array.to_slice a)
    let s3 := alloc.vec.Vec.deref msg
    let s4 ← hash.chain_blocks N seed.state s1 s2 s3
    let o1 := expect_back s4
    let s5 := get_mut_back o1
    let a1 := to_slice_mut_back s5
    wots.wots_sign_loop1 N len a1 (alloc.vec.Vec.new Std.U8) 0#usize
