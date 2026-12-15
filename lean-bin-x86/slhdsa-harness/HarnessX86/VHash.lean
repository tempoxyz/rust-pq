import HarnessX86.VPost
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

variable {par ml : Nat}

theorem readSlice (e : Area v sp m) (b : inputBase ≤ a) (h : a+n ≤ bssEnd) :
    HMsg.Slice m (sp-512) a n := by
  have := e.lo
  have := bot.2.2.2.2
  exact ⟨by omega,Or.inl (by omega),e.rd b h⟩

theorem messageSlice (e : Area v sp m) (pool : Pool m off) (b : Arena.base ≤ a)
    (h : a+n ≤ cursor) : HMsg.Slice m (sp-512) a n := by
  have := e.lo
  obtain ⟨_,_,x,y,z⟩ := bot
  exact ⟨by omega,Or.inl (by omega),pool.rd b (by omega)⟩

def textDigest (v : V) (p : Spec.Params) (m : Memory) (data : Bytes) :=
  Spec.Hmsg p (outBytes m v.signature v.n) (outBytes m seed v.n) (outBytes m (seed+v.n) v.n) data

theorem textLen (pr : Profile v p) (m : Memory) (data : Bytes) : (textDigest v p m data).length = p.m := by
  simp only [textDigest,Spec.Hmsg,pr.family,Spec.shake256_length]

theorem hashPrivate (b : FrontShape v) (lo : bssEnd+2048 ≤ sp) (le : off+n ≤ limit)
    (f : MemFrame m m1 (HMsg.writes (sp-512) (sp+v.ho) off n)) :
    MemFrame m m1 (privateUse v sp) ∧ Outside (sp+v.root) v.n (HMsg.writes (sp-512) (sp+v.ho) off n) := by
  have := b.bounds
  have : Arena.base+limit = cursor := rfl
  obtain ⟨_,_,x,y,_⟩ := bot
  exact ⟨f.mono (by simp [HMsg.writes,privateUse];intros;omega),by simp [HMsg.writes];omega⟩

theorem Engine.invoke (c : Engine v p) (e : Area v sp s.mem) (g : Shared s.mem off)
    (pc : s.rip = BitVec.ofNat 64 v.h.pc) (h : Calling v p s sp par ptr ml)
    (b : Arena.base ≤ ptr) (le : ptr+ml ≤ cursor) (pos : 0 < ml) (budget : off+p.m ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 v.hm) s fun t =>
      HMsg.Result s t (sp-512) (sp+v.ho) off p.m
        (textDigest v p s.mem (outBytes s.mem ptr ml)) := by
  have pr := c.code.pr
  have l := c.code.branch.tail.route.layout
  have lo := e.lo
  have top := e.hi
  have al := e.al
  have fr : v.frame=v.save+56 := rfl
  have bounds := c.layout.bounds
  have := l.size
  have := pr.form
  obtain ⟨sa,sb,_,ba,bb⟩ := pr.fits l
  obtain ⟨fa,fb,ra,rb⟩ := pr.fitsInput l
  have := bot.2.2
  have space : HMsg.Space s.mem (sp-512) := ⟨by omega,by omega,by omega,e.wr (by omega) (by omega)⟩
  have sh : sp-512+488=sp-24 := by omega
  have mh : sp-512+496=sp-16 := by omega
  unfold textDigest
  have cv := c.hash.correct p pr.family (pr.width.trans l.len.symm) pr.digest.1 s (sp-512) (sp+v.ho)
    off v.signature seed (seed+v.n) ptr ml v.hm space g
  rw [pr.width] at cv
  refine cv ?_ ?_ ?_ (messageSlice e g.pool b le)
    pc (by rw [sh];exact h.stack) h.dst h.size h.r h.pk h.root h.msg (by rw [mh];exact h.sz)
    pos (by omega) (by omega) (by omega) (e.wr (by omega) (by omega)) budget l.after.2.2.2
    (by rw [sh];exact h.ret)
  · exact readSlice e fa (by omega)
  · exact readSlice e ba bb
  · exact readSlice e ra rb

end Verify
end HarnessX86.Process
