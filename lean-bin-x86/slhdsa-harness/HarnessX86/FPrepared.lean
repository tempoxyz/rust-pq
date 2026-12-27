import HarnessX86.FEngine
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

def preimage (f : F) (z : Args) (h j : Nat) (m : Memory) :=
  outBytes m z.seed f.n ++ ({z.address with word2:=h,word3:=j} : Spec.Adrs).bytes

theorem Engine.prepared (b : Engine f l) (e : Space f z s.mem)
    (c : Core f z s) (pc : s.rip = BitVec.ofNat 64 l.one.head)
    (r0 : s.regs 0 = 0) (r15 : s.regs 15 = 0) (r14 : s.regs 14 = BitVec.ofNat 64 j)
    (init : sponge s.mem (z.sp+f.aa) = Spec.Keccak.initial)
    (d : Fields f z s.mem h) (hh : h < 2^32) (hj : j < 2^32) :
    ReachesRet image (BitVec.ofNat 64 l.two.done) s fun t =>
      Stream.Keep 15 s t ∧ MemFrame s.mem t.mem (block f z.sp) ∧
      sponge t.mem (z.sp+f.aa) = mix (preimage f z h j s.mem) ∧ t.mem.readLE (z.sp+f.aa+200) 8 = f.n+32 := by
  have g := b.layout
  have a := g.between
  have bb := g.above
  have n := g.size
  have low := g.low
  have top := e.hi
  have ha := e.seedTop
  have far := e.seedAway
  have be := g.be
  have fr : f.frame=f.acc+264 := rfl
  have pos : s.mem.readLE (z.sp+f.aa+200) 8 = 0 := congrArg Prod.snd init
  refine chain (b.one.feed (Or.inr rfl) g.positive pc c.stack c.seed r15 (pos:=0) r0
    (by omega) (by omega) (by omega) (by omega) (e.wr (by omega) (by omega)) e.seed pos) ?_
  rintro t tp ⟨kt,t0,ft,pt,vt⟩
  have w : Fields f z t.mem h := by
    refine ⟨(ft.readLE _ _ ?_).trans d.layer,(ft.readLE _ _ ?_).trans d.tree,
      (ft.readLE _ _ ?_).trans d.typ,(ft.readLE _ _ ?_).trans d.kp,(ft.readLE _ _ ?_).trans d.height⟩ <;>
      simp <;> omega
  rw [Nat.zero_add] at t0
  rw [init,Nat.add_zero] at vt
  refine chain (b.ser t z h j tp ((kt 4 (by decide) (by decide)).trans c.stack)
    ((kt 14 (by decide) (by decide)).trans r14) hh hj (by omega)
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) w) ?_
  rintro u up ⟨ku,u0,u15,mu⟩
  obtain ⟨fu,addr⟩ := words_ok t.mem (z.sp+f.bb) z h j e.tree
  rw [← mu] at fu addr
  have f0 := ft.trans fu (rs'' := block f z.sp) (by simp [block];intros;omega)
  have v0 := u0.trans t0
  have u4 := (((kt.trans ku) 4 (by decide) (by decide)).trans c.stack)
  have pu : u.mem.readLE (z.sp+f.aa+200) 8 = f.n := by
    rw [fu.readLE _ _ (by simp;omega)]
    simpa using pt
  refine (b.two.feed (Or.inl rfl) (by decide) up u4 u4 u15 v0
    (by omega) (by omega) (by omega) (by omega)
    ((f0.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((f0.accessible _ _ _).trans (e.rd (by omega) (by omega))) pu).mono ?_
  rintro w ⟨kw,_,fw,pw,vw⟩
  refine ⟨(kt.trans ku).trans kw,f0.trans fw (by simp [block];intros;omega),?_,pw⟩
  rw [vw,addr,sponge_frame fu _ (by simp;omega),vt,preimage,mix,List.foldl_append]

end Forest
end HarnessX86.Process
