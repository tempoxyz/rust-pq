import HarnessX86.OLoad
import HarnessX86.OFinish
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

theorem sizes (h : Real q) (e : Space q z m) (sz : xs.length=z.rem) :
    (q.fill z xs).length+q.s≤256 ∧
    ((q.padded z xs).length=q.b ∨ (q.padded z xs).length=2*q.b) := by
  have a := digits h e.diff
  have b := (shape h).width
  simp only [Kind.padded,Kind.fill,List.length_append,List.length_singleton,List.length_replicate,
    sz,Digest.tlen]
  omega

/-- Both code paths, including an empty remainder, the optional second
    padding block, and all reserve and grow calls. The length counter
    includes the caller's already-compressed prefix. -/
theorem run (h : Real q) (e : Space q z s.mem) (r : enter q z s) (pool : Pool s.mem z.origin)
    (pc : s.rip=BitVec.ofNat 64 q.body) :
    ReachesRet image (BitVec.ofNat 64 q.next) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧
      ∃ ptr off, Output q z s t ptr off (q.padded z (suffix z s.mem)) := by
  have sz : (suffix z s.mem).length=z.rem := out_len ..
  have bound := (sizes h e sz).1
  refine chain (load h e r pool pc) ?_
  rintro t tp ⟨ft,bk,sum,ptr,cap,off,bt,h0,st⟩
  have et := e.pass ft
  refine chain (padding h et bt sz tp h0 st bk sum) ?_
  rintro u up ⟨fu,bu⟩
  have eu := et.pass fu
  refine chain (available h eu bu bound up) ?_
  rintro w wp ⟨rg,fw,p,c,o,b⟩
  refine (emit h (eu.pass fw) b bound wp rg).mono ?_
  rintro y ⟨fy,oy⟩
  have joinF {a b c : Memory} (f : MemFrame a b (footprint q z)) (g : MemFrame b c (footprint q z)) :
      MemFrame a c (footprint q z) := f.trans g (fun _ _ o => ⟨o,o⟩)
  exact ⟨joinF (joinF ft fu) (joinF fw fy),p,o,oy⟩

end Sha.Tail
end HarnessX86.Process
