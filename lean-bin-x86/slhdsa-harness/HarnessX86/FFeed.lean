import HarnessX86.FPrepared
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

theorem Space.lane (e : Space f z m) (g : Layout f) (v : MemFrame m m1 (block f z.sp))
    (r : m1.regions = m.regions) : Space f z m1 := e.worked (wide g v) r

theorem outside (g : Layout f) {b : Nat} (h : b=f.x ∨ b=f.y) :
    Outside (sp+b) f.n (block f sp) ∧ b+f.n ≤ f.acc := by
  have := g.between
  have := g.above
  have := g.along
  have := g.apart
  have := g.xy
  simp [block];omega

theorem Engine.join (b : Engine f l) (e : Space f z s.mem) (c : Core f z s)
    (pc : s.rip = BitVec.ofNat 64 l.two.done)
    (pos : s.mem.readLE (z.sp+f.aa+200) 8 = f.n+32) :
    ReachesRet image (BitVec.ofNat 64 l.four.done) s fun t =>
      Stream.Keep 15 s t ∧ MemFrame s.mem t.mem (block f z.sp) ∧
      sponge t.mem (z.sp+f.bb) =
        (outBytes s.mem (z.sp+l.src) f.n ++ outBytes s.mem (z.sp+l.dst) f.n).foldl
          Spec.Keccak.feed (sponge s.mem (z.sp+f.aa)) ∧
      t.mem.readLE (z.sp+f.bb+200) 8 = f.n+32+f.n+f.n := by
  have g := b.layout
  have hi := e.hi
  have n := g.size
  have hit := g.between
  have top := g.above
  have fr : f.frame = f.acc+264 := rfl
  obtain ⟨ox,sx⟩ := outside (sp:=z.sp) g b.src
  obtain ⟨oy,sy⟩ := outside (sp:=z.sp) g b.dst
  have xout : z.sp+f.bb+208 ≤ z.sp+l.src ∨ z.sp+l.src+f.n ≤ z.sp+f.bb := by
    simp [block] at ox;omega
  have yout : z.sp+f.bb+208 ≤ z.sp+l.dst ∨ z.sp+l.dst+f.n ≤ z.sp+f.bb := by
    simp [block] at oy;omega
  refine chain (clone b.ab e pc c.stack c.br c.ar b.first (by omega) (by omega) (by omega)) ?_
  rintro t tp ⟨kt,ft,vt⟩
  have ct := c.pass g kt (Or.inr rfl)
  have pt := (show t.mem.readLE (z.sp+f.bb+200) 8 = s.mem.readLE (z.sp+f.aa+200) 8 from
    congrArg Prod.snd vt).trans pos
  have frame : MemFrame s.mem t.mem (block f z.sp) := ft.mono (by simp [block];intros;omega)
  refine chain (b.a t z.sp _ tp ct.stack (by omega)
    ((ft.accessible _ _ _).trans (e.rd (by omega) (by omega))) pt) ?_
  rintro u up ⟨ku,u0,u15,mu⟩
  have tu := kt.trans ku
  have u4 := (c.pass g tu (Or.inr rfl)).stack
  refine chain (b.three.feed (Or.inl rfl) g.positive up u4 u4 u15 u0 (by omega) (by omega) (by omega)
    xout (by rw [mu,ft.accessible];exact e.wr (by omega) (by omega))
    (by rw [mu,ft.accessible];exact e.rd (by omega) (by omega)) (by rw [mu,pt])) ?_
  rintro v vp ⟨kv,v0,fv,pv,vv⟩
  rw [mu] at fv vv
  have vf := frame.trans fv (rs'' := block f z.sp) (by simp [block];intros;omega)
  refine chain (b.b v vp) ?_
  rintro w wp ⟨kw,w0,w15,mw⟩
  have tw := (tu.trans kv).trans kw
  have w4 := (c.pass g tw (Or.inr rfl)).stack
  refine (b.four.feed (Or.inl rfl) g.positive wp w4 w4 w15 (w0.trans v0) (by omega) (by omega) (by omega)
    yout (by rw [mw,vf.accessible];exact e.wr (by omega) (by omega))
    (by rw [mw,vf.accessible];exact e.rd (by omega) (by omega)) (by rw [mw,pv])).mono ?_
  rintro y ⟨ky,_,fy,py,vy⟩
  rw [mw] at fy vy
  refine ⟨tw.trans ky,vf.trans fy (by simp [block];intros;omega),?_,py⟩
  rw [vy,vv,vt,bytes_frame frame _ _ ox,bytes_frame vf _ _ oy,List.foldl_append]

end Forest
end HarnessX86.Process
