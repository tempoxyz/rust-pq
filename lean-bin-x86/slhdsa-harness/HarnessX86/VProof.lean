import HarnessX86.VDigest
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

variable {par pm cp : Nat}

theorem check_eq (pr : Profile v p) (m : Memory) (msg ctx : Bytes) (short : ctx.length < 256) :
    verdict p (outBytes m seed v.n) (outBytes m (seed+v.n) v.n)
      (outBytes m v.signature p.sigBytes) (textDigest v p m (Spec.withContext msg ctx)) =
    Spec.slhVerify p msg (outBytes m v.signature p.sigBytes) ctx (outBytes m seed (2*v.n)) := by
  have := pr.form
  rw [Spec.slhVerify,ite_eq_right (by omega),Spec.slhVerifyInternal,ite_eq_right (by simp [out_len])]
  simp only [Spec.block,Nat.zero_mul,Nat.one_mul,List.drop_zero,pr.width]
  rw [← out_drop m seed v.n (2*v.n) (by omega),← out_take m seed v.n _ (by omega),
    ← out_take m (seed+v.n) v.n _ (by omega),← out_take m v.signature v.n _ (by omega)]
  simp only [verdict,textDigest,pr.width,adr]

theorem Engine.evaluate (c : Engine v p) (e : Area v sp s.mem) (g : Shared s.mem 0) (q : Params s.mem par p)
    (sl : Slices s.mem pm cp msg ctx) (pc : s.rip = BitVec.ofNat 64 v.pc)
    (h : Start v s sp par pm msg.length cp ctx.length p.sigBytes) :
    ReachesRet image (BitVec.ofNat 64 v.ep) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ stored v sp s t.mem ∧ MemFrame s.mem t.mem (during v sp) ∧
      answer t (Spec.slhVerify p msg (outBytes s.mem v.signature p.sigBytes) ctx (outBytes s.mem seed (2*v.n))) := by
  have pr := c.code.pr
  have l := c.code.branch.tail.route.layout
  have lo := e.lo
  obtain ⟨fa,fb,ra,rb⟩ := pr.fitsInput l
  obtain ⟨_,_,_,ba,bb⟩ := pr.fits l
  have hi := sl.msgHi
  have lmsg : msg.length ≤ 0x100000 := by
    have := sl.msgLo;unfold bssEnd inputSize at hi;omega
  have dm := pr.digest
  refine bind (c.context e g q sl pc h) ?_
  rintro t tp rt ⟨h0,st,ft,⟨ptr,cap,off,small,pos,gt,vec⟩⟩
  have bound : off+p.m+72000 ≤ limit := by unfold limit;omega
  have te := e.during ft rt
  have smallD : Digest p (Arena.base+off) (off+p.m) := ⟨by omega,by omega,by omega⟩
  refine bind (c.digest te gt (q.during ft lo) tp h0 (Spec.withContext msg ctx) vec pos
    (by rw [Context.encoded_len];omega) (by omega)) ?_
  rintro u up ru ⟨hu,pu,fu,key,dg⟩
  refine (c.code.verdict (te.internal fu ru) pu up hu smallD dg key bound).mono ?_
  rintro y ⟨y4,fy,res⟩
  have ff := fu.trans fy (fun _ _ h => ⟨h,h⟩)
  refine ⟨y4,stored.pass st ff lo,ft.trans (toDuring ff) (fun _ _ h => ⟨h,h⟩),?_⟩
  rw [unchanged lo ba bb fu,unchanged lo ra rb fu,unchanged lo fa fb fu,
    check_eq pr t.mem msg ctx sl.short,untouched lo fa fb ft,untouched lo ba (by omega : seed+2*v.n ≤ bssEnd) ft] at res
  exact res

/-- All data-dependent branches of the linked verifier, including the
comparison on invalid signatures, through the System V return. -/
theorem Engine.correct (c : Engine v p) (e : Area v sp s.mem) (g : Shared s.mem 0) (q : Params s.mem par p)
    (sl : Slices s.mem pm cp msg ctx) (pc : s.rip = BitVec.ofNat 64 v.pc)
    (h : Start v s sp par pm msg.length cp ctx.length p.sigBytes)
    (ret : Nat) (ra : s.mem.readLE (sp+v.frame-8) 8 = ret) (hr : ret < 2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+v.frame) ∧ saved s t ∧ MemFrame s.mem t.mem (during v sp) ∧
      answer t (Spec.slhVerify p msg (outBytes s.mem v.signature p.sigBytes) ctx (outBytes s.mem seed (2*v.n))) := by
  have lo := e.lo
  have := bot.2.2
  have fr : v.frame=v.save+56 := rfl
  refine chain (c.evaluate e g q sl pc h) ?_
  rintro t tp ⟨t4,st,ft,out⟩
  refine (c.code.branch.tail.close s t sp ret tp t4 e.hi hr
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) st
    ((ft.readLE _ _ (by simp [during];omega)).trans ra)).mono ?_
  rintro u ⟨u4,sv,mu,u0⟩
  exact ⟨u4,sv,by rw [mu];exact ft,by unfold answer;rw [u0];exact out⟩

end Verify
end HarnessX86.Process
