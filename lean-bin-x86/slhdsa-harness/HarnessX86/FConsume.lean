import HarnessX86.FFold
import HarnessX86.FStart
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

theorem Fold.run (b : Fold f) (g : Layout f) (o : Places f) (e : Space f z s.mem)
    (c : Core f z s) (pc : s.rip = BitVec.ofNat 64 f.preFold)
    (idx : s.mem.readLE (z.sp+f.idx) 8 = i) (il : i < z.k)
    (num : s.mem.readLE (z.sp+f.num) 8 = z.k) (pos : s.mem.readLE (z.sp+f.acc+200) 8 < 136) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.k then f.finish else f.head)) s fun t =>
      AtHead f z t (i+1) ∧ MemFrame s.mem t.mem (rowAreas f z.sp) ∧
      t.mem.readLE (z.sp+f.acc+200) 8 < 136 ∧
      sponge t.mem (z.sp+f.acc) =
        (outBytes s.mem (z.sp+f.x) f.n).foldl Spec.Keccak.feed (sponge s.mem (z.sp+f.acc)) := by
  have := e.lo
  have := e.hi
  have := g.along
  have := g.above
  have := g.ar
  have := g.br
  have := o.bounds
  have fr : f.frame=f.acc+264 := rfl
  have bs : 0x230000 ≤ bssEnd := by decide
  refine chain (b.load s z.sp _ pc c.stack (by omega) (e.rd (by omega) (by omega)) rfl) ?_
  rintro t tp ⟨kt,t14,t15,t0,mt⟩
  have ct : Core f z t :=
    ⟨(kt 4 (by decide)).trans c.stack,(kt 13 (by decide)).trans c.seed,(kt 5 (by decide)).trans c.height,
      (kt f.ar (by simp;omega)).trans c.ar,(kt f.br (by simp;omega)).trans c.br⟩
  have sep : Outside (z.sp+f.x) f.n (rateAreas z.sp f.acc) := by simp [rateAreas];omega
  refine chain (b.stream.run t z.sp z.sp g.positive tp ct.stack ct.stack t14 t15 (by simp [Stream.Bound])
    (by rw [mt,t0]) (by rw [mt];exact pos) (by omega) (by change z.sp+f.acc+208 ≤ _;omega)
    (by change z.sp+f.x+f.n ≤ _;omega) sep
    (by rw [mt];exact e.wr (by omega) (by change z.sp-248+(248+f.acc+208) ≤ _;omega))
    (by rw [mt];exact e.rd (by omega) (by change z.sp+f.x+f.n ≤ _;omega))
    (by rw [mt];exact e.const)) ?_
  rintro u up ⟨ku,fu,pu,vu⟩
  change MemFrame t.mem u.mem (rateAreas z.sp f.acc) at fu
  change sponge u.mem (z.sp+f.acc) =
    (outBytes t.mem (z.sp+f.x) f.n).foldl _ (sponge t.mem (z.sp+f.acc)) at vu
  rw [mt] at fu vu
  have cu := ct.pass g ku (Or.inl rfl)
  have f0 : MemFrame s.mem u.mem (rowAreas f z.sp) :=
    fu.mono (by simp [rowAreas,nodeAreas,climbAreas,hashAreas,block,rateAreas];intros;omega)
  refine (b.turn u z.sp i z.k up cu.stack il e.k.2 (by omega)
    ((fu.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((fu.readLE _ _ (by simp [rateAreas];omega)).trans idx)
    ((f0.readLE _ _ (o.table z.sp).2.2.2.2.1).trans num)).mono ?_
  rintro w ⟨sw,w4,w2,mw⟩
  exact ⟨⟨cu.saved g sw (w4.trans cu.stack),w2⟩,by rw [mw];exact f0,by rw [mw];exact pu,by rw [mw];exact vu⟩

end Forest
end HarnessX86.Process
