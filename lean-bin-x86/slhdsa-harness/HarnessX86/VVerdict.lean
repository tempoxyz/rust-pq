import HarnessX86.VBranch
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

def verdict (p : Spec.Params) (pk rootSig sig dg : Bytes) :=
  let T := Spec.digestTree p dg
  let L := Spec.digestLeaf p dg
  let key := Spec.forsPkFromSig p ((sig.drop p.n).take p.forsSigBytes) (dg.take p.mdBytes) pk (adr T L)
  Spec.htVerify p key (sig.drop (p.n+p.forsSigBytes)) pk T L rootSig

theorem cutTree (pr : Profile v p) (m : Memory) (ptr : Nat) :
    let sig := outBytes m v.signature p.sigBytes
    let dg := outBytes m ptr p.m
    let T := Spec.digestTree p dg
    let L := Spec.digestLeaf p dg
    Spec.htVerify p (reconstructed v p m ptr T L) (outBytes m (v.ht p) (v.total p))
      (outBytes m seed v.n) T L (outBytes m (seed+v.n) v.n) =
      verdict p (outBytes m seed v.n) (outBytes m (seed+v.n) v.n) sig dg := by
  have := pr.form
  have := pr.cut.2.1
  have w := pr.width
  simp only [verdict,reconstructed]
  rw [← out_drop m v.signature (p.n+p.forsSigBytes) p.sigBytes (by omega),
    ← out_drop m v.signature p.n p.sigBytes (by omega),← out_take _ _ p.forsSigBytes _ (by omega),
    ← out_take _ _ p.mdBytes _ (by omega),w,show p.sigBytes-(v.n+p.forsSigBytes)=v.total p by omega,
    ← Nat.add_assoc v.signature v.n]

theorem unchanged (lo : bssEnd+2048 ≤ sp) (b : inputBase ≤ a) (h : a+n ≤ bssEnd)
    (f : MemFrame m m1 (internal v sp)) : outBytes m1 a n = outBytes m a n :=
  bytes_frame f _ _ (by have := bot.2.2.1;simp [internal];omega)

theorem Branch.finish (c : Branch v) (pr : Profile v p) (e : Area v sp s.mem)
    (w : Prepared v p s sp ptr (Spec.digestTree p dg) (Spec.digestLeaf p dg))
    (pool : Pool s.mem off) (budget : off+72000 ≤ limit)
    (d : Digest p ptr off) (ht : Spec.digestTree p dg < 2^64) (hl : Spec.digestLeaf p dg < 2^32)
    (digest : outBytes s.mem ptr p.m = dg)
    (key : root v s.mem sp = outBytes s.mem (seed+v.n) v.n) :
    ReachesRet image (BitVec.ofNat 64 v.ep) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem (internal v sp) ∧
      answer t (verdict p (outBytes s.mem seed v.n) (outBytes s.mem (seed+v.n) v.n)
        (outBytes s.mem v.signature p.sigBytes) dg) := by
  have g := c.tail.route.layout
  have lo := e.lo
  obtain ⟨a,b,_,d1,d2⟩ := pr.fits g
  refine bind (c.run pr e w pool budget d ht hl) ?_
  rintro t tp rt ⟨t4,k,st,⟨last,bg,pt⟩,ft,rootT,value⟩
  refine (c.tail.ht pr (e.internal ft rt) st pt bg tp t4 k ht hl).mono ?_
  rintro u ⟨u4,fu,out⟩
  refine ⟨u4,ft.trans (fromPath g fu) (fun _ _ h => ⟨h,h⟩),?_⟩
  rw [value,unchanged lo a b ft,unchanged lo d1 d2 ft,rootT,key,← digest] at out
  rw [cutTree pr s.mem ptr,digest] at out
  exact out

end Verify
end HarnessX86.Process
