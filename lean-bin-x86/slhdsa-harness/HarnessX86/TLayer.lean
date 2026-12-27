import HarnessX86.TProduce
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {out src n : Nat}

def Owned (v : H) (sp origin credit : Nat) (m : Memory) (xs : Bytes) :=
  ∃ ptr cap off, Held v sp origin credit ptr cap off m xs ∧ Cached v sp ptr m

theorem keepOld (v0 : Held v sp origin credit ptr cap off m xs)
    (c : Engine v) (lo : bssEnd+4096≤sp) (f : MemFrame m m1 (SignTree.changes v.w sp off))
    (b : MemFrame m1 m2 (recoveryArea v sp first)) (h : off≤first)
    (po : Pool m2 last) (lb : off≤last) (ub : last≤off+16000)
    (cache : Cached v sp ptr m) :
    Held v sp origin (credit+16000) ptr cap last m2 xs ∧ Cached v sp ptr m2 := by
  obtain ⟨v1,_,_,_,_,p1⟩ := c.layout.sep sp off lo
  obtain ⟨v2,p2,_⟩ := c.places.recovery sp first lo
  have := Append.consts
  have := v0.pool.free
  have ro : 0<cap → Outside ptr xs.length (SignTree.changes v.w sp off) := by
    intro pos
    have := v0.range pos
    have keep := c.places.span sp off ptr xs.length (.inl (by omega)) (.inl (by omega))
    exact keep.2.2.2.2.2.2
  have joined : MemFrame m m2 (SignTree.changes v.w sp off ++ recoveryArea v sp first) := by
    exact f.trans b (by intro a n o;rw [Janus.outside_append] at o;exact o)
  refine ⟨?_,?_⟩
  · have head : Outside (sp+v.vec) 24 (SignTree.changes v.w sp off ++ recoveryArea v sp first) :=
      by rw [Janus.outside_append];exact ⟨v1,v2⟩
    refine v0.shift joined head (fun pos => ?_) po lb ub
    have := v0.range pos
    rw [Janus.outside_append];exact ⟨ro pos,by simp [recoveryArea];omega⟩
  · intro eq
    rw [b.readLE _ _ p2,f.readLE _ _ (p1 eq),cache eq]

theorem Engine.layer (c : Engine v) (pr : Verify.Profile v.s.v p) (live : Live z p)
    (e : Meta v z.sp out p pk sk s.mem) (pc : s.rip=BitVec.ofNat 64 v.c.beginLayer)
    (inp : SignChain.In v.c z s xs.length) (msg : outBytes s.mem (z.sp+v.msg) v.n=md)
    (vec : Owned v z.sp origin credit s.mem xs)
    (budget : origin+credit+16000+4*(xs.length+p.xmssSigBytes)≤limit) :
    ReachesRet image (BitVec.ofNat 64 v.advance) s fun t =>
      reg v t z.sp z.tree (z.layer+1) p.xmssSigBytes ∧ t.regs 3=s.regs 3 ∧
      t.regs v.c.ar=BitVec.ofNat 64 (z.sp+v.raw) ∧
      t.regs v.old=BitVec.ofNat 64 (xs.length+p.xmssSigBytes) ∧
      MemFrame s.mem t.mem (changes v z.sp origin) ∧
      outBytes t.mem (z.sp+v.msg) v.n=value z p md sk pk ∧
      Owned v z.sp origin (credit+16000) t.mem (xs++signed z p md sk pk) := by
  obtain ⟨pt,ct,o,h,k⟩ := vec
  have lo := e.space.lo
  have := h.bound
  have := h.start
  have : limit<2^47 := by decide
  refine bind (c.produce pr live e h.pool (by omega) pc inp (by omega) msg) ?_
  rintro t tp rt ⟨t3,ft,cache,regs,tlen,src,mid,a,b,first0,tptr,pre⟩
  refine bind (c.restoreMsg pr live pre tp regs tlen tptr cache) ?_
  rintro u up ru ⟨u3,r,fu,⟨last,low,high,post⟩,data,sig⟩
  obtain ⟨held,save⟩ := keepOld h c lo ft fu a post (by omega) (by omega) k
  have f1 := joinLayer ft (cover fu a)
  have eu := e.pass c.places f1 (ru.trans rt)
  have away : 0<ct → pt+ct≤src := fun pos => Nat.le_trans (h.vec.prior pos).2 first0
  have top := pre.last
  rw [Nat.add_assoc origin credit 16000] at budget
  refine (c.append.run up r eu.space held save (c.sigSize pr) (by omega) (by omega) away budget).mono ?_
  rintro a0 ⟨r1,a3,ar,old,fa,pt1,cap1,o1,q1,p1⟩
  rw [sig] at q1
  have before : MemFrame s.mem t.mem (SignTree.changes v.w z.sp origin) :=
    ft.mono (by
      rintro x n ⟨a,b,d,q,am,de,t,ly,kp,tab,ld,tr,be,v0,ca,mm,rest⟩
      have bound : x+n≤Arena.base+origin ∨ cursor+8≤x := q
      have safe : x+n≤Arena.base+o ∨ cursor+8≤x := by omega
      exact ⟨a,b,d,safe,am,de,t,ly,kp,tab,ld,tr,be,v0,ca,safe,rest⟩)
  have roads0 := (cover (origin:=origin) fu (by omega)).trans fa (rs'' := roads v z.sp origin)
    (by simp [roads,growArea] <;> intros <;> omega)
  exact ⟨r1,(a3.trans u3).trans t3,ar.trans r.1.2.2,old,joinLayer before roads0,
    (bytes_frame fa _ _ (c.places.root z.sp origin lo).1).trans data,pt1,cap1,o1,q1,p1⟩

end SignHT
end HarnessX86.Process
