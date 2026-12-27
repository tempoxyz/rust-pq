import HarnessX86.CItem
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

abbrev Buffer (r : C) (sp : Nat) (m : Memory) (origin ptr cap off : Nat) (xs : Bytes) :=
  Append.Held m (sp+r.v.chain.d) origin 0 ptr cap off xs

theorem pass (l : LayoutW r) (lo : bssEnd+4096 ≤ sp) (b : Buffer r sp m origin ptr cap off xs)
    (f : MemFrame m m1 (one r sp)) : Buffer r sp m1 origin ptr cap off xs := by
  obtain ⟨bot,eq,top,_⟩ := Append.consts
  have := b.pool.free
  refine b.pass f (l.ranges sp).1 ?_ (b.pool.pass f (by simp [one,work,scratch,ab];omega)
    (by simp [one,work,scratch,ab];omega))
  intro h
  obtain ⟨_,_,h1⟩ := b.vec.right b.pool h
  have := b.vec.fits
  simp [one,work,scratch,ab];omega

def At (r : C) (z : Args) (s : State) (origin i : Nat) (xs : Bytes) :=
  Row r z s i ∧ s.regs 6 = BitVec.ofNat 64 xs.length ∧ ∃ ptr cap off,
  Buffer r z.sp s.mem origin ptr cap off xs ∧ s.mem.readLE (z.sp+r.v.chain.cache) 8=ptr

theorem Body.round (c : Body r) (fam : p.family=.shake) (w : p.n=r.n)
    (e : Env r z s.mem origin dp ds pk sk) (pc : s.rip=BitVec.ofNat 64 r.row)
    (u : At r z s origin i xs) (il : i<r.wlen) (budget : origin+4*(xs.length+r.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=r.wlen then r.outer else r.row)) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (area r z.sp origin) ∧ At r z t origin (i+1) (xs++item z p sk pk ds i) := by
  have g := c.layout
  have l := c.chain.layout
  have lo := e.space.lo
  have hi := e.space.hi
  have := g.main.size
  have : limit<2^47 := by decide
  obtain ⟨row,h6,pt,ct,o,h,cache⟩ := u
  refine bind (c.itemOk fam w e pc row h6 il (by omega)) ?_
  rintro t tp rt ⟨kt,ct0,lk,idx,ft,vt⟩
  have et := e.pass g (subOne ft) rt
  obtain ⟨src,width,mode,aux,lr⟩ := g.append
  have args : Append.inputs r.v.chain t z.sp pt xs.length := by
    refine ⟨by omega,fun _=>(ft.readLE _ _ (g.ranges _).2.1).trans cache,fun _=>lk,by omega,by omega⟩
  refine bind (c.append.runCached tp ct0.1 args (by omega) (by omega) e.space.al
    (et.space.wr (by omega) (by omega)) (pass g lo h ft) (by omega)) ?_
  rintro a ap ra ⟨fa,ptr,cap,off,vec,⟨a4,_,al,k,re⟩,cached⟩
  have ff : MemFrame s.mem a.mem (area r z.sp origin) :=
    ft.trans fa (by
      rintro a n ⟨d0,c0,b0,rest⟩
      have first : a+n ≤ z.sp-808 ∨ z.sp ≤ a := rest.1
      exact ⟨rest,by simp only [Append.area,Janus.outside_cons,Janus.outside_nil];exact ⟨by omega,d0,c0,b0,trivial⟩⟩)
  have ea := e.pass g ff (ra.trans rt)
  obtain ⟨ri,rl,rk⟩ := g.restore
  have tag := re _ _ ri
  rw [idx] at tag
  rw [lr,width] at al
  rw [src,width,vt] at vec
  refine (c.turn a z.sp i ap a4 tag il hi (ea.space.wr (by omega) (by omega)) ea.book.size).mono ?_
  rintro b ⟨kb,b6,b2,bi,mb⟩
  obtain ⟨not3,not15,na,nr,n13,reg⟩ := c.registers
  obtain ⟨k3,ktree,ka⟩ := g.kept
  have pair : kept s b := kt.trans ⟨(kb _ (by decide) not3).trans (k _ k3),(kb _ (by decide) not15).trans (k _ ktree)⟩
  refine ⟨pair,by rw [mb];exact ff,⟨(kb _ (by decide) (Ne.symm g.turn.1)).trans a4,
    (kb _ l.ar.1 na).trans ((k _ ka).trans ct0.2),pair.2.trans row.2.2.1,bi,?_,?_⟩,?_,ptr,cap,off,
    by rw [mb];exact vec,by rw [mb];exact cached mode⟩
  · have br : b.regs r.layerReg=a.regs r.layerReg := by
      rcases reg with h2|h13
      · rw [h2];exact b2
      · exact kb _ (by rw [h13];decide) nr
    rw [br,re _ _ rl,et.book.address]
  · intro eq
    rw [kb _ (by decide) n13,re _ _ (rk eq),et.book.leaf]
  · rw [b6,al,List.length_append,itemLen fam,w]

end SignChain
end HarnessX86.Process
