import Slhdsa.Funs
open Aeneas Aeneas.Std Result
namespace slhdsa.PlatformAdapter

/-- [slhdsa::adapter::sign_into]:
    Source: 'src/adapter.rs', lines 67:0-99:1
    Visibility: public -/
def adapter.sign_into
  (N : Std.Usize) (p : params.Params) (m : Slice Std.U8) (ctx : Slice Std.U8)
  (sk : Slice Std.U8) (has_addrnd : Bool) (addrnd : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (false, sig)
  else
    let b ← adapter.sk_ok N p sk
    if b
    then
      let b1 ← adapter.addrnd_ok N has_addrnd addrnd
      if b1
      then
        let i1 := Slice.len sig
        let i2 ← params.Params.sig_bytes p
        if i1 != i2
        then ok (false, sig)
        else
          let rand ← adapter.randomizer N sk has_addrnd addrnd
          let i3 := Slice.len m
          if i3 >= 1024#usize
          then
            let o ← slh.slh_sign p m ctx sk rand
            match o with
            | none => ok (false, sig)
            | some s =>
              let s1 := alloc.vec.Vec.deref s
              let sig1 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 sig s1
              ok (true, sig1)
          else
            let mp ← slh.with_context m ctx
            let s := alloc.vec.Vec.deref mp
            let s1 ← slh.slh_sign_internal p s sk rand
            let s2 := alloc.vec.Vec.deref s1
            let sig1 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 sig s2
            ok (true, sig1)
      else ok (false, sig)
    else ok (false, sig)

end slhdsa.PlatformAdapter
