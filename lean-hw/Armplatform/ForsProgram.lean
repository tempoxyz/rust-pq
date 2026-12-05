import Armplatform.Parents
open Aeneas Aeneas.Std Result ControlFlow Error
open slhdsa
namespace slhdsa.PlatformFors.Program
@[rust_loop_body]
def fors.fors_batch_loop2_loop1.body
  {N : Std.Usize} (i : Std.U32) (z : Std.U32) (a : Array Std.U8 N)
  (a1 : Array Std.U32 8#usize) (a2 : Array Std.U64 8#usize) (i1 : Std.U32)
  (i2 : Std.U64) (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32)
  (lvl : Std.U32) (cnt : Std.Usize) (vals : Array (Array Std.U8 N) 128#usize)
  (j : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U8 N) 128#usize) × Std.Usize) (Array
    (Array Std.U8 N) 128#usize))
  := do
  if j < cnt
  then
    let i7 ← lift (core.num.U32.saturating_sub z lvl)
    let i8 ← i <<< i7
    let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from j
    let i9 ←
      core.result.Result.expect core.num.error.DebugTryFromIntError r (toStr
        "a batch has at most 128 leaves")
    let idx ← lift (core.num.U32.saturating_add i8 i9)
    let s ← lift (Array.to_slice vals)
    let i10 ← lift (core.num.Usize.saturating_mul j 2#usize)
    let left ← util.node_at s i10
    let s1 ← lift (Array.to_slice vals)
    let i11 ← lift (core.num.Usize.saturating_mul j 2#usize)
    let i12 ← lift (core.num.Usize.saturating_add i11 1#usize)
    let right ← util.node_at s1 i12
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut vals)
    let (o, get_mut_back) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 N)) s2 j
    let vals1 ←
      match o with
      | none => let s3 := get_mut_back none
                ok (to_slice_mut_back s3)
      | some _ =>
        do
        let a3 ←
          address.Adrs.with_word2
            {
              layer := i1,
              tree := i2,
              typ := i3,
              keypair := i4,
              word2 := i5,
              word3 := i6
            } lvl
        let a4 ← address.Adrs.with_word3 a3 idx
        let v ←
          hash.thash_pair { pk_seed := a, state := a1, state512 := a2 } a4 left
            right
        let s3 := get_mut_back (some v)
        ok (to_slice_mut_back s3)
    let j1 ← lift (core.num.Usize.saturating_add j 1#usize)
    ok (cont (vals1, j1))
  else ok (done vals)

@[rust_loop]
def fors.fors_batch_loop2_loop1
  {N : Std.Usize} (i : Std.U32) (z : Std.U32) (a : Array Std.U8 N)
  (a1 : Array Std.U32 8#usize) (a2 : Array Std.U64 8#usize) (i1 : Std.U32)
  (i2 : Std.U64) (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32)
  (vals : Array (Array Std.U8 N) 128#usize) (lvl : Std.U32) (cnt : Std.Usize)
  (j : Std.Usize) :
  Result (Array (Array Std.U8 N) 128#usize)
  := do
  loop
    (fun (vals1, j1) => fors.fors_batch_loop2_loop1.body i z a a1 a2 i1 i2 i3
      i4 i5 i6 lvl cnt vals1 j1)
    (vals, j)

@[rust_loop_body]
def fors.fors_batch_loop2.body (target : Target)
  {N : Std.Usize} (i : Std.U32) (z : Std.U32) (i1 : Std.U32) (i2 : Std.U64)
  (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32)
  (seed : hash.Seed N) (blocks : Array (Array Std.U8 64#usize) 128#usize)
  (start : Array Std.U32 128#usize) («end» : Array Std.U32 128#usize)
  (vals : Array (Array Std.U8 N) 128#usize) (lvl : Std.U32) (cnt : Std.Usize) :
  Result (ControlFlow ((hash.Seed N) × (Array (Array Std.U8 64#usize)
    128#usize) × (Array Std.U32 128#usize) × (Array Std.U32 128#usize) ×
    (Array (Array Std.U8 N) 128#usize) × Std.U32 × Std.Usize) (Array (Array
    Std.U8 N) 128#usize))
  := do
  if lvl <= z
  then
    if N = 16#usize
    then
      let (blocks1, start1, end1) ←
        fors.fors_batch_loop2_loop0 i z i1 i2 i3 i4 i5 i6 blocks start «end»
          vals lvl cnt 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks1)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
          (Array Std.U8 64#usize)) s { start := 0#usize, «end» := cnt }
      let (seed1, blocks2) ←
        match o with
        | none =>
          let s1 := get_mut_back none
          let blocks3 := to_slice_mut_back s1
          ok (seed, blocks3)
        | some bs =>
          do
          let s1 ← lift (Array.to_slice start1)
          let s2 ← lift (Array.to_slice end1)
          let bs1 ← hash.chain_blocks N seed.state bs s1 s2
          let s3 := get_mut_back (some bs1)
          let blocks3 := to_slice_mut_back s3
          ok (seed, blocks3)
      let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut vals)
      let s2 ← lift (Array.to_slice blocks2)
      let s3 ← fors.values_into s1 s2 cnt
      let cnt1 ← cnt >>> 1#i32
      let lvl1 ← lift (core.num.U32.saturating_add lvl 1#u32)
      let vals1 := to_slice_mut_back1 s3
      ok (cont (seed1, blocks2, start1, end1, vals1, lvl1, cnt1))
    else
      let a ←
        address.Adrs.with_word2
          {
            layer := i1,
            tree := i2,
            typ := i3,
            keypair := i4,
            word2 := i5,
            word3 := i6
          } lvl
      let i7 ← lift (core.num.U32.saturating_sub z lvl)
      let i8 ← i <<< i7
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut vals)
      let (j, s1) ← parents target seed.state512 a i8 s cnt
      let vals1 := to_slice_mut_back s1
      let vals2 ←
        fors.fors_batch_loop2_loop1 i z seed.pk_seed seed.state seed.state512
          i1 i2 i3 i4 i5 i6 vals1 lvl cnt j
      let cnt1 ← cnt >>> 1#i32
      let lvl1 ← lift (core.num.U32.saturating_add lvl 1#u32)
      ok (cont (seed, blocks, start, «end», vals2, lvl1, cnt1))
  else ok (done vals)

@[rust_loop]
def fors.fors_batch_loop2 (target : Target)
  {N : Std.Usize} (i : Std.U32) (z : Std.U32) (seed : hash.Seed N)
  (i1 : Std.U32) (i2 : Std.U64) (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32)
  (i6 : Std.U32) (blocks : Array (Array Std.U8 64#usize) 128#usize)
  (start : Array Std.U32 128#usize) («end» : Array Std.U32 128#usize)
  (vals : Array (Array Std.U8 N) 128#usize) (lvl : Std.U32) (cnt : Std.Usize) :
  Result (Array (Array Std.U8 N) 128#usize)
  := do
  loop
    (fun (seed1, blocks1, start1, end1, vals1, lvl1, cnt1) =>
      fors.fors_batch_loop2.body target i z i1 i2 i3 i4 i5 i6 seed1 blocks1 start1
      end1 vals1 lvl1 cnt1)
    (seed, blocks, start, «end», vals, lvl, cnt)

@[rust_loop_body]
def fors.fors_pk_from_sig_loop1.body (target : Target)
  {N : Std.Usize} (sig : Slice Std.U8) (adrs : address.Adrs) (log_t : Std.U32)
  (k : Std.Usize) (stride : Std.Usize) (seed : hash.Seed N)
  (blocks : Array (Array Std.U8 64#usize) 35#usize)
  (idx : Array Std.U32 35#usize) («end» : Array Std.U32 35#usize)
  (vals : Array (Array Std.U8 N) 35#usize) (height : Std.U32) :
  Result (ControlFlow ((hash.Seed N) × (Array (Array Std.U8 64#usize)
    35#usize) × (Array Std.U32 35#usize) × (Array Std.U32 35#usize) × (Array
    (Array Std.U8 N) 35#usize) × Std.U32) ((hash.Seed N) × (Array (Array
    Std.U8 N) 35#usize)))
  := do
  if height < log_t
  then
    if N = 16#usize
    then
      let (blocks1, idx1, end1) ←
        fors.fors_pk_from_sig_loop1_loop0 sig adrs k stride blocks idx «end»
          vals height 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks1)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
          (Array Std.U8 64#usize)) s { start := 0#usize, «end» := k }
      let (seed1, blocks2) ←
        match o with
        | none =>
          let s1 := get_mut_back none
          let blocks3 := to_slice_mut_back s1
          ok (seed, blocks3)
        | some bs =>
          do
          let s1 ← lift (Array.to_slice idx1)
          let s2 ← lift (Array.to_slice end1)
          let bs1 ← hash.chain_blocks N seed.state bs s1 s2
          let s3 := get_mut_back (some bs1)
          let blocks3 := to_slice_mut_back s3
          ok (seed, blocks3)
      let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut vals)
      let s2 ← lift (Array.to_slice blocks2)
      let s3 ← fors.values_into s1 s2 k
      let height1 ← lift (core.num.U32.saturating_add height 1#u32)
      let vals1 := to_slice_mut_back1 s3
      ok (cont (seed1, blocks2, idx1, end1, vals1, height1))
    else
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut vals)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          (Array Std.U8 N)) s { «end» := k }
      let (seed1, idx1, vals1, i) ←
        match o with
        | none =>
          let s1 := get_mut_back none
          let vals2 := to_slice_mut_back s1
          ok (seed, idx, vals2, 0#usize)
        | some vs =>
          do
          let i1 ← lift (core.num.U32.saturating_add height 1#u32)
          let a ← address.Adrs.with_word2 adrs i1
          let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut idx)
          let i2 ← lift (UScalar.cast .Usize log_t)
          let i3 ← lift (UScalar.cast .Usize height)
          let (i4, vs1, s2) ←
            PlatformFors.pathParents target seed.state512 a vs s1 sig i2 i3
          let idx2 := to_slice_mut_back1 s2
          let s3 := get_mut_back (some vs1)
          let vals2 := to_slice_mut_back s3
          ok (seed, idx2, vals2, i4)
      let (idx2, vals2) ←
        fors.fors_pk_from_sig_loop1_loop1 sig seed1 adrs k stride idx1 vals1
          height i
      let height1 ← lift (core.num.U32.saturating_add height 1#u32)
      ok (cont (seed1, blocks, idx2, «end», vals2, height1))
  else ok (done (seed, vals))

@[rust_loop]
def fors.fors_pk_from_sig_loop1 (target : Target)
  {N : Std.Usize} (sig : Slice Std.U8) (seed : hash.Seed N)
  (adrs : address.Adrs) (log_t : Std.U32) (k : Std.Usize) (stride : Std.Usize)
  (blocks : Array (Array Std.U8 64#usize) 35#usize)
  (idx : Array Std.U32 35#usize) («end» : Array Std.U32 35#usize)
  (vals : Array (Array Std.U8 N) 35#usize) (height : Std.U32) :
  Result ((hash.Seed N) × (Array (Array Std.U8 N) 35#usize))
  := do
  loop
    (fun (seed1, blocks1, idx1, end1, vals1, height1) =>
      fors.fors_pk_from_sig_loop1.body target sig adrs log_t k stride seed1 blocks1
      idx1 end1 vals1 height1)
    (seed, blocks, idx, «end», vals, height)

end slhdsa.PlatformFors.Program
