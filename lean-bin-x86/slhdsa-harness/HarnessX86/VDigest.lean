import HarnessX86.VHash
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

variable {par cap : Nat}

theorem textStable (pr : Profile v p) (l : Layout v) (lo : bssEnd+2048 ≤ sp)
    (f : MemFrame m m1 (during v sp)) (msg : Bytes) : textDigest v p m1 msg = textDigest v p m msg := by
  have := pr.form
  obtain ⟨fa,fb,ra,rb⟩ := pr.fitsInput l
  obtain ⟨_,_,_,ba,bb⟩ := pr.fits l
  rw [textDigest,textDigest,untouched lo fa (by omega : v.signature+v.n ≤ bssEnd) f,
    untouched lo ba bb f,untouched lo ra rb f]

theorem Engine.digest (c : Engine v p) (e : Area v sp s.mem) (g : Shared s.mem off)
    (q : Params s.mem par p) (pc : s.rip = BitVec.ofNat 64 v.ct) (h : InContext v p sp par s)
    (data : Bytes) (v0 : Vec s.mem (sp+v.co) ptr cap off data) (pos : 0 < cap)
    (nonzero : 0 < data.length) (budget : off+p.m ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 v.hm) s fun t =>
      Hashed v p t sp par (Arena.base+off) ∧ Pool t.mem (off+p.m) ∧
      MemFrame s.mem t.mem (internal v sp) ∧ Verify.root v t.mem sp = outBytes t.mem (seed+v.n) v.n ∧
      outBytes t.mem (Arena.base+off) p.m = textDigest v p s.mem data := by
  have l := c.code.branch.tail.route.layout
  have pr := c.code.pr
  have lo := e.lo
  have top := e.hi
  have qs := q.top
  have botR : 0x2034ec ≤ bssEnd := by decide
  obtain ⟨rc,_,a,b,last⟩ := bot
  obtain ⟨_,_,ra,rb⟩ := pr.fitsInput l
  obtain ⟨first,_,mx⟩ := v0.right g.pool pos
  have left := v0.fits
  refine bind (c.prepare e q pc h v0.pointer v0.len (by omega)) ?_
  rintro t tp rt ⟨call,ft,key⟩
  have fp := transferArea ft
  have fi := c.layout.subset fp
  have te := e.internal fi rt
  have tg := g.pass ft rt (by simp [transferZone];omega) (by simp [transferZone];omega)
  refine bind (c.invoke te tg tp call first (by omega) nonzero budget) ?_
  rintro u up ru ⟨u4,sv,pool,vec,fu⟩
  obtain ⟨fpu,rootGap⟩ := hashPrivate c.layout lo budget fu
  have ff := fp.trans fpu (fun _ _ x => ⟨x,x⟩)
  have internalF := c.layout.subset ff
  have newQ := q.during (toDuring internalF) lo
  have cv : outBytes t.mem ptr data.length = data :=
    (bytes_frame ft _ _ (by simp [transferZone];omega)).trans v0.value
  rw [cv,textStable pr l lo (toDuring fi) data] at vec
  have len := vec.len
  have out := vec.value
  rw [textLen pr] at len out
  refine ReachesRet.done up ⟨⟨?_,c.keepMore call.body sv,by omega,
    accessible_mono _ newQ.read (by omega) (by omega),newQ.high,h.data.pass c.layout lo ff,
    vec.pointer,len⟩,pool,internalF,?_,out⟩
  · rw [u4,show sp-512+496=sp-16 by omega]
  · rw [rootEq v sp fu rootGap,key,unchanged lo ra rb internalF]

end Verify
end HarnessX86.Process
