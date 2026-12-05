import Armwide.Keygen
import Armwide.DispatchProgram

open Aeneas Aeneas.Std Result
namespace slhdsa.Armwide.Keygen.Dispatcher

open slhdsa.Armwide.Public.Dispatcher (Cpu)

abbrev sha256.arm_wide.available [Cpu] := Public.Dispatcher.sha256.arm_wide.available

section
variable [Cpu] [Features]

def wots.wots_pk_gen
  {N : Std.Usize} (sk_seed : Array Std.U8 N) (seed : hash.Seed N)
  (adrs : address.Adrs) :
  Result (Array Std.U8 N)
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
    then wots.arm.pk_gen sk_seed seed adrs
    else
      let i ← lift (core.num.Usize.saturating_mul 2#usize N)
      let len ← lift (core.num.Usize.saturating_add i params.LEN2)
      let blocks ← wots.sk_blocks sk_seed seed adrs
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
          (Array Std.U8 64#usize)) s { start := 0#usize, «end» := len }
      let (seed1, blocks1) ←
        match o with
        | none =>
          let s1 := get_mut_back none
          let blocks2 := to_slice_mut_back s1
          ok (seed, blocks2)
        | some bs =>
          do
          let a := Array.repeat 67#usize 0#u32
          let s1 ← lift (Array.to_slice a)
          let _ ← params.W - 1#u32
          let i1 ← lift (Std.U32.wrapping_sub params.W 1#u32)
          let a1 := Array.repeat 67#usize i1
          let s2 ← lift (Array.to_slice a1)
          let bs1 ← hash.chain_blocks N seed.state bs s1 s2
          let s3 := get_mut_back (some bs1)
          let blocks2 := to_slice_mut_back s3
          ok (seed, blocks2)
      let a ← address.Adrs.with_type adrs address.WOTS_PK
      let pk_adrs ← address.Adrs.with_keypair a adrs.keypair
      let s1 ← lift (Array.to_slice blocks1)
      let o1 ←
        core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice (Array
          Std.U8 64#usize)) s1 { start := 0#usize, «end» := len }
      match o1 with
      | none => ok (Array.repeat N 0#u8)
      | some bs => hash.thash_values seed1 pk_adrs bs
  else
    let i ← lift (core.num.Usize.saturating_mul 2#usize N)
    let len ← lift (core.num.Usize.saturating_add i params.LEN2)
    let blocks ← wots.sk_blocks sk_seed seed adrs
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
    let (o, get_mut_back) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U8 64#usize)) s { start := 0#usize, «end» := len }
    let (seed1, blocks1) ←
      match o with
      | none =>
        let s1 := get_mut_back none
        let blocks2 := to_slice_mut_back s1
        ok (seed, blocks2)
      | some bs =>
        do
        let a := Array.repeat 67#usize 0#u32
        let s1 ← lift (Array.to_slice a)
        let _ ← params.W - 1#u32
        let i1 ← lift (Std.U32.wrapping_sub params.W 1#u32)
        let a1 := Array.repeat 67#usize i1
        let s2 ← lift (Array.to_slice a1)
        let bs1 ← hash.chain_blocks N seed.state bs s1 s2
        let s3 := get_mut_back (some bs1)
        let blocks2 := to_slice_mut_back s3
        ok (seed, blocks2)
    let a ← address.Adrs.with_type adrs address.WOTS_PK
    let pk_adrs ← address.Adrs.with_keypair a adrs.keypair
    let s1 ← lift (Array.to_slice blocks1)
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 64#usize)) s1 { start := 0#usize, «end» := len }
    match o1 with
    | none => ok (Array.repeat N 0#u8)
    | some bs => hash.thash_values seed1 pk_adrs bs

end

/-- Both branches of the Rust dispatcher compute the same WOTS public key at
the leaf addresses constructed by XMSS, for either SHA-512 feature result. -/
theorem dispatch_eq_scalar [cpu : Cpu] [Features] {N : Usize} (p : params.Params) (hp : PN p N)
    (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk seed) (a : address.Adrs)
    (reachable : hashAddr (slhdsa.adrsS a)=slhdsa.adrsS a) :
    wots.wots_pk_gen sk seed a = slhdsa.wots.wots_pk_gen sk seed a := by
  unfold wots.wots_pk_gen
  rcases hp.nok with h|h|h <;> simp only [h,bind_ok,ite_true,sha256.arm_wide.available,Public.Dispatcher.sha256.arm_wide.available] <;> cases cpu.wide
  all_goals first | rfl | exact pk_gen_eq_scalar p hp sk seed hs a reachable

end slhdsa.Armwide.Keygen.Dispatcher
