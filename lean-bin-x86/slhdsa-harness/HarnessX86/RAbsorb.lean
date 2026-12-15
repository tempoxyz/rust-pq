import HarnessX86.RSeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def chainHead (r : R) (z : Args) (i j : Nat) (m : Memory) :=
  outBytes m z.seed r.n ++ (W.messageAddr z.forW i j).bytes

theorem Engine.adrs (h : Engine r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 r.body) (rj : s.regs r.jr = BitVec.ofNat 64 j)
    (hi : i < 256) (hj : j < 15) (b : Fields r z s.mem i) :
    ReachesRet image (BitVec.ofNat 64 r.two.done) s fun t =>
      stable s t ∧ MemFrame s.mem t.mem (ab r z.sp) ∧
      sponge t.mem (z.sp+r.aa) =
        (chainHead r z i j s.mem).foldl Spec.Keccak.feed Spec.Keccak.initial ∧
      t.mem.readLE (z.sp+r.aa+200) 8 = r.n+32 := by
  have l := h.layout
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  have slots := h.slots
  refine chain (h.begin e c pc) ?_
  rintro t tp ⟨kt,t0,ft,it,pt⟩
  have bt := b.pass ft (by simp;omega) (by simp;omega)
  refine chain (h.emit t z i j tp (kt.2.1.trans c.stack) ((kt.index h.live).trans rj)
    hi hj (by omega) (by rw [ft.accessible];exact e.wr (by omega) (by omega)) bt) ?_
  rintro u up ⟨ku,u0,u5,mu⟩
  have fu : MemFrame t.mem u.mem [(z.sp+r.bb,z.sp+r.bb+32)] := by rw [mu];exact W.addrWords_frame ..
  have f := ft.trans fu (rs'' := ab r z.sp) (by simp [ab];intros;omega)
  have same := ku.2.1.trans (kt.2.1.trans c.stack)
  refine (shortLoop (B r) h.two h.bEnd (by change 5 ≠ 4;decide) (by change 3 ≤ 4;decide)
    (by change 4 ≠ 5;decide) (by change 0 < 32;decide) u z.sp z.sp r.n up same same u5
    (u0.trans t0) (by change r.n+32 < 136;omega) (by change z.sp+r.aa+208 ≤ _;omega)
    (by change z.sp+r.bb+32 ≤ _;omega) (.inl (by change z.sp+r.aa+208 ≤ z.sp+r.bb;omega))
    (by rw [f.accessible];exact e.wr (by omega) (by change z.sp+r.aa+208 ≤ _;omega))
    (by rw [f.accessible];exact e.rd (by omega) (by change z.sp+r.bb+32 ≤ _;omega))
    (by rw [fu.readLE _ _ (by change Outside (z.sp+r.aa+200) 8 _;simp;omega)];exact pt)).mono ?_
  rintro v ⟨_,_,kv,fv,pv,ev⟩
  change MemFrame u.mem v.mem [(z.sp+r.aa,z.sp+r.aa+208)] at fv
  refine ⟨(kt.trans ku).trans (stable.held kv),f.trans fv (by simp [ab];intros;omega),?_,pv⟩
  change sponge v.mem (z.sp+r.aa) = (outBytes u.mem (z.sp+r.bb) 32).foldl _ (sponge u.mem (z.sp+r.aa)) at ev
  rw [ev,sponge_frame fu _ (by simp;omega),it,mu,W.addrWords_ok _ _ _ _ _ hi e.tree,
    chainHead,List.foldl_append]

def chainInput (r : R) (z : Args) (i j : Nat) (m : Memory) :=
  chainHead r z i j m ++ outBytes m (z.sp+r.x) r.n

theorem Engine.absorb (h : Engine r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 r.body) (rj : s.regs r.jr = BitVec.ofNat 64 j)
    (hi : i < 256) (hj : j < 15) (b : Fields r z s.mem i) :
    ReachesRet image (BitVec.ofNat 64 r.three.done) s fun t =>
      stable s t ∧ MemFrame s.mem t.mem (ab r z.sp) ∧
      sponge t.mem (z.sp+r.bb) =
        (chainInput r z i j s.mem).foldl Spec.Keccak.feed Spec.Keccak.initial ∧
      t.mem.readLE (z.sp+r.bb+200) 8 = r.n+32+r.n := by
  have l := h.layout
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  have xa := l.xa
  have xb := l.xb
  refine bind (h.adrs e c pc rj hi hj b) ?_
  rintro t tp rt ⟨kt,ft,it,pt⟩
  have et := e.ab ft rt
  have ct := c.pass h.live kt
  refine chain (h.copyAB.run et tp ct.stack ct.br ct.ar l.copy1 (by omega) (by omega) (by omega)) ?_
  rintro u up ⟨ku,fu,eu⟩
  have f := ft.trans fu (rs'' := ab r z.sp) (by simp [ab];intros;omega)
  have k := kt.trans ku
  have pu : u.mem.readLE (z.sp+r.bb+200) 8 = r.n+32 := (congrArg Prod.snd eu).trans pt
  refine chain (h.resume u z.sp _ up (k.2.1.trans c.stack) (by omega)
    (by rw [f.accessible];exact e.rd (by omega) (by omega)) pu) ?_
  rintro v vp ⟨kv,v0,v5,mv⟩
  have v4 := kv.2.1.trans (k.2.1.trans c.stack)
  refine (shortLoop (C r) h.three h.cEnd (by change 5 ≠ 4;decide) (by change 3 ≤ 4;decide)
    (by change 4 ≠ 5;decide) l.positive v z.sp z.sp (r.n+32) vp v4 v4 v5 v0
    (by change r.n+32+r.n < 136;omega) (by change z.sp+r.bb+208 ≤ _;omega)
    (by change z.sp+r.x+r.n ≤ _;omega) (.inr (by change z.sp+r.x+r.n ≤ z.sp+r.bb;omega))
    (by rw [mv,f.accessible];exact e.wr (by omega) (by change z.sp+r.bb+208 ≤ _;omega))
    (by rw [mv,f.accessible];exact e.rd (by omega) (by change z.sp+r.x+r.n ≤ _;omega))
    (by rw [mv];exact pu)).mono ?_
  rintro w ⟨_,_,kw,fw,pw,ew⟩
  change MemFrame v.mem w.mem [(z.sp+r.bb,z.sp+r.bb+208)] at fw
  change sponge w.mem (z.sp+r.bb) = (outBytes v.mem (z.sp+r.x) r.n).foldl _ (sponge v.mem (z.sp+r.bb)) at ew
  rw [mv] at fw ew
  refine ⟨(k.trans kv).trans (stable.held kw),f.trans fw (by simp [ab];intros;omega),?_,pw⟩
  rw [ew,eu,it,bytes_frame f _ _ (by simp [ab];omega),chainInput,List.foldl_append]

end Recovery
end HarnessX86.Process
