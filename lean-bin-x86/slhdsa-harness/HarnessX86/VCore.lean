import HarnessX86.VParsed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

theorem Profile.fitsInput (pr : Profile v p) (l : Layout v) :
    inputBase ≤ v.signature ∧ v.signature+p.sigBytes ≤ bssEnd ∧
    inputBase ≤ seed+v.n ∧ seed+v.n+v.n ≤ bssEnd := by
  have := pr.bound
  have := l.size
  unfold V.signature seed bssEnd inputSize;omega

theorem Decode.verdict {par : Nat} (c : Decode v p) (e : Area v sp s.mem) (pool : Pool s.mem off)
    (pc : s.rip = BitVec.ofNat 64 v.hm) (h : Hashed v p s sp par ptr) (d : Digest p ptr off)
    (value : outBytes s.mem ptr p.m = dg) (key : root v s.mem sp = outBytes s.mem (seed+v.n) v.n)
    (budget : off+72000 ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 v.ep) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem (internal v sp) ∧
      answer t (Verify.verdict p (outBytes s.mem seed v.n) (outBytes s.mem (seed+v.n) v.n)
        (outBytes s.mem v.signature p.sigBytes) dg) := by
  have g := c.branch.tail.route.layout
  obtain ⟨a,b,d1,d2⟩ := c.pr.fitsInput g
  obtain ⟨_,_,_,b1,b2⟩ := c.pr.fits g
  obtain ⟨tree,leaf⟩ := small_fields c.pr dg
  refine bind (c.read e pool pc h d value) ?_
  rintro t _ rt ⟨wt,vt,kt,pt,ft⟩
  rw [key,← unchanged e.lo d1 d2 ft] at kt
  refine (c.branch.finish c.pr (e.internal ft rt) wt pt budget d tree leaf vt kt).mono ?_
  rintro u ⟨u4,fu,res⟩
  rw [unchanged e.lo b1 b2 ft,unchanged e.lo d1 d2 ft,unchanged e.lo a b ft] at res
  exact ⟨u4,ft.trans fu (fun _ _ h => ⟨h,h⟩),res⟩

end Verify
end HarnessX86.Process
