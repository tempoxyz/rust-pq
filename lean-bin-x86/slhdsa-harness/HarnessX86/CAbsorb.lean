import HarnessX86.CEngine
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

def pre (r : C) (z : Args) (i j : Nat) (m : Memory) :=
  outBytes m (z.sp+r.v.pk) r.n ++ (W.messageAddr z.forW i j).bytes

def message (r : C) (z : Args) (i j : Nat) (m : Memory) :=
  pre r z i j m ++ outBytes m (z.sp+r.x) r.n

theorem Engine.adr (h : Engine r) (e : SignF.Space r.v z.sp s.mem) (c : Core r z s i j)
    (pc : s.rip = BitVec.ofNat 64 r.body) (hi : i<256) (hj : j<15) (ht : z.tree<2^64)
    (b : Fields r z s.mem d) :
    ReachesRet image (BitVec.ofNat 64 r.second.done) s fun t =>
      Stream.Keep r.ix s t ∧ MemFrame s.mem t.mem (ab r z.sp) ∧
      sponge t.mem (z.sp+r.aa) = (pre r z i j s.mem).foldl Spec.Keccak.feed Spec.Keccak.initial ∧
      t.mem.readLE (z.sp+r.aa+200) 8 = r.n+32 := by
  have l := h.layout
  have := l.width
  have := l.between
  have := l.above
  have := l.ix
  have := e.hi
  refine chain (h.seed e c pc) ?_
  rintro t tp ⟨kt,t0,ft,it,pt⟩
  have ct := c.pass l kt
  have bt := b.pass l (ft.mono (by simp [work,scratch,ab] <;> intros <;> omega))
  refine chain (h.emit t z i j d tp ct.stack ct.jr ct.ir hi hj (by omega)
    (by rw [ft.accessible];exact e.wr (by omega) (by omega)) bt) ?_
  rintro u up ⟨ku,u0,ui,mu⟩
  have fu : MemFrame t.mem u.mem [(z.sp+r.bb,z.sp+r.bb+32)] := by rw [mu];exact W.addrWords_frame ..
  have f := ft.trans fu (rs'' := ab r z.sp) (by simp [ab];intros;omega)
  have cu := ct.pass l ku
  refine (shortLoop r.two h.b h.bEnd (by change r.ix≠4;omega) (by change 3≤4;decide)
    (by change 4≠r.ix;omega) (by change 0<32;decide) u z.sp z.sp r.n up cu.stack cu.stack ui
    (u0.trans t0) (by change r.n+32<136;omega) (by change z.sp+r.aa+208≤_;omega)
    (by change z.sp+r.bb+32≤_;omega) (.inl (by change z.sp+r.aa+208≤z.sp+r.bb;omega))
    (by rw [f.accessible];exact e.wr (by omega) (by change z.sp+r.aa+208≤_;omega))
    (by rw [f.accessible];exact e.rd (by omega) (by change z.sp+r.bb+32≤_;omega))
    (by rw [fu.readLE _ _ (by change Outside (z.sp+r.aa+200) 8 _;simp;omega)];exact pt)).mono ?_
  rintro v ⟨_,_,kv,fv,pv,ev⟩
  change MemFrame u.mem v.mem [(z.sp+r.aa,z.sp+r.aa+208)] at fv
  refine ⟨(kt.trans ku).trans (Stream.keepOfHeld kv),f.trans fv (by simp [ab];intros;omega),?_,pv⟩
  change sponge v.mem (z.sp+r.aa) = (outBytes u.mem (z.sp+r.bb) 32).foldl _ (sponge u.mem (z.sp+r.aa)) at ev
  rw [ev,sponge_frame fu _ (by simp;omega),it,mu,W.addrWords_ok _ _ _ _ _ hi ht,pre,List.foldl_append]

theorem Engine.absorb (h : Engine r) (e : SignF.Space r.v z.sp s.mem) (c : Core r z s i j)
    (pc : s.rip = BitVec.ofNat 64 r.body) (hi : i<256) (hj : j<15) (ht : z.tree<2^64)
    (b : Fields r z s.mem d) :
    ReachesRet image (BitVec.ofNat 64 r.ba) s fun t =>
      Stream.Keep r.ix s t ∧ MemFrame s.mem t.mem (ab r z.sp) ∧
      sponge t.mem (z.sp+r.aa) = (message r z i j s.mem).foldl Spec.Keccak.feed Spec.Keccak.initial ∧
      t.mem.readLE (z.sp+r.aa+200) 8 = r.n+32+r.n := by
  have l := h.layout
  have := l.width
  have := l.between
  have := l.above
  have := l.ix
  have := e.hi
  have := l.slots
  have := l.xy
  have sep := l.xa
  refine bind (h.adr e c pc hi hj ht b) ?_
  rintro t tp rt ⟨kt,ft,it,pt⟩
  have et := spacePass e (expand ft) rt
  have ct := c.pass l kt
  refine bind (h.copyAB.run et tp ct.stack ct.ar l.copy.1 (by omega) (by omega) (by omega)) ?_
  rintro u up ru ⟨ku,fu,eu⟩
  have f := ft.trans fu (rs'' := ab r z.sp) (by simp [ab];intros;omega)
  have k := kt.trans ku
  have pu : u.mem.readLE (z.sp+r.bb+200) 8 = r.n+32 := (congrArg Prod.snd eu).trans pt
  refine chain (h.resume u z.sp _ up (c.pass l k).stack (by omega)
    (by rw [f.accessible];exact e.rd (by omega) (by omega)) pu) ?_
  rintro v vp ⟨kv,v0,vi,mv⟩
  have v4 := (c.pass l (k.trans kv)).stack
  refine bind (shortLoop r.three h.c h.cEnd (by change r.ix≠4;omega) (by change 3≤4;decide)
    (by change 4≠r.ix;omega) l.width.2.1 v z.sp z.sp (r.n+32) vp v4 v4 vi v0
    (by change r.n+32+r.n<136;omega) (by change z.sp+r.bb+208≤_;omega)
    (by change z.sp+r.x+r.n≤_;omega) (by dsimp only [C.three];omega)
    (by rw [mv,f.accessible];exact e.wr (by omega) (by change z.sp+r.bb+208≤_;omega))
    (by rw [mv,f.accessible];exact e.rd (by omega) (by change z.sp+r.x+r.n≤_;omega))
    (by rw [mv];exact pu)) ?_
  rintro w wp rw0 ⟨_,_,kw,fw,pw,ew⟩
  change MemFrame v.mem w.mem [(z.sp+r.bb,z.sp+r.bb+208)] at fw
  change sponge w.mem (z.sp+r.bb) = (outBytes v.mem (z.sp+r.x) r.n).foldl _ (sponge v.mem (z.sp+r.bb)) at ew
  rw [mv] at fw ew rw0
  have whole := f.trans fw (rs'' := ab r z.sp) (by simp [ab];intros;omega)
  have ew0 := spacePass e (expand whole) (rw0.trans (ru.trans rt))
  have keep := (k.trans kv).trans (Stream.keepOfHeld kw)
  have cw := c.pass l keep
  refine (h.copyBA.run ew0 wp cw.stack cw.ar l.copy.2 (by omega) (by omega) (by omega)).mono ?_
  rintro a ⟨ka,fa,ea⟩
  refine ⟨keep.trans ka,whole.trans fa (by simp [ab];intros;omega),?_,(congrArg Prod.snd ea).trans pw⟩
  rw [ea,ew,eu,it,bytes_frame f _ _ (by simp [ab];omega),message,List.foldl_append]

end SignChain
end HarnessX86.Process
