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
    let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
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
    let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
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
      let i ← lift (core.num.Usize.saturating_mul 2#usize N)
      let len ← lift (core.num.Usize.saturating_add i params.LEN2)
      let msg ← wots.wots_digits m
      let blocks ← wots.sk_blocks sk_seed seed adrs
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
          (Array Std.U8 64#usize)) s { start := 0#usize, «end» := len }
      let blocks1 ←
        match o with
        | none => let s1 := get_mut_back none
                  ok (to_slice_mut_back s1)
        | some bs =>
          do
          let a := Array.repeat 67#usize 0#u32
          let s1 ← lift (Array.to_slice a)
          let s2 := alloc.vec.Vec.deref msg
          let bs1 ← hash.chain_blocks N seed.state bs s1 s2
          let s3 := get_mut_back (some bs1)
          ok (to_slice_mut_back s3)
      wots.wots_sign_loop0 N len blocks1 (alloc.vec.Vec.new Std.U8) 0#usize
  else
    let i ← lift (core.num.Usize.saturating_mul 2#usize N)
    let len ← lift (core.num.Usize.saturating_add i params.LEN2)
    let msg ← wots.wots_digits m
    let blocks ← wots.sk_blocks sk_seed seed adrs
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
    let (o, get_mut_back) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U8 64#usize)) s { start := 0#usize, «end» := len }
    let blocks1 ←
      match o with
      | none => let s1 := get_mut_back none
                ok (to_slice_mut_back s1)
      | some bs =>
        do
        let a := Array.repeat 67#usize 0#u32
        let s1 ← lift (Array.to_slice a)
        let s2 := alloc.vec.Vec.deref msg
        let bs1 ← hash.chain_blocks N seed.state bs s1 s2
        let s3 := get_mut_back (some bs1)
        ok (to_slice_mut_back s3)
    wots.wots_sign_loop1 N len blocks1 (alloc.vec.Vec.new Std.U8) 0#usize