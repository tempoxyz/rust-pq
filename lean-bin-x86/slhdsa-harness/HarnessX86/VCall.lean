import HarnessX86.VReady
import HarnessX86.VMove
import HarnessX86.VAdvance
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

structure Route (v : V) : Prop where
  layout : Layout v
  sep : separated v
  launch : Launch v
  recov : Recovery.Code v.r
  move : Move v
  advance : Advance v
  preserve : ∀ {s t : State} {a w i x T : Nat}, waitRegs v s a w i x T → saved s t → waitRegs v t a w i x T

theorem route16 : Route v16 := by
  refine ⟨layout16,sep16,launch16,Recovery.code16,move16,advance16,?_⟩
  rintro s t a w i x T ⟨h1,h2,h3,h4,h5⟩ k
  exact ⟨k.r12.trans h1,k.r13.trans h2,k.r15.trans h3,k.r5.trans h4,k.r14.trans h5⟩
theorem route24 : Route v24 := by
  refine ⟨layout24,sep24,launch24,Recovery.code24,move24,advance24,?_⟩
  rintro s t a w i x T ⟨h1,h2,h3,h4,h5⟩ k
  exact ⟨k.r12.trans h1,k.r13.trans h2,k.r15.trans h3,k.r5.trans h4,k.r14.trans h5⟩
theorem route32 : Route v32 := by
  refine ⟨layout32,sep32,launch32,Recovery.code32,move32,advance32,?_⟩
  rintro s t a w i x T ⟨h1,h2,h3,h4,h5⟩ k
  exact ⟨k.r15.trans h1,k.r3.trans h2,k.r13.trans h3,k.r5.trans h4,k.r14.trans h5⟩
abbrev V.block (v : V) (p : Spec.Params) (m : Memory) (x : Nat) :=
  outBytes m (v.ht p+x) p.xmssSigBytes

abbrev V.parent (v : V) (p : Spec.Params) (m : Memory) (sp x i T L : Nat) :=
  Spec.xmssPkFromSig p L (v.block p m x) (outBytes m (sp+v.node) v.n)
    (outBytes m seed v.n) {Spec.Adrs.zero with layer := i, tree := T}

theorem Route.call (c : Route v) (pr : Profile v p) (e : Area v sp s.mem)
    (r : Static v sp p s.mem) (pool : Pool s.mem off) (budget : off+3072 ≤ limit)
    (pc : s.rip = BitVec.ofNat 64 v.loop) (w : live v s sp (v.ht p) p.xmssSigBytes i x T L)
    (hi : i < p.d) (ht : T < 2^64) (hl : L < 2^32) (le : x+p.xmssSigBytes ≤ v.total p) :
    ReachesRet image (BitVec.ofNat 64 v.back) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-32) ∧ waitRegs v t (v.ht p) p.xmssSigBytes i (x+p.xmssSigBytes) T ∧
      MemFrame s.mem t.mem (paths v sp) ∧ (∃ last, off ≤ last ∧ last ≤ off+3072 ∧ Pool t.mem last) ∧
      outBytes t.mem (sp+v.tmp) v.n = v.parent p s.mem sp x i T L := by
  have g := c.layout
  have lo := e.lo
  have hi47 := e.hi
  have d := pr.valid.d_le
  have hp := pr.valid.hp_le
  obtain ⟨sb,st,b,bl,bh⟩ := pr.fits g
  obtain ⟨o,_,a,l,top⟩ := bot
  have ii : i < 2^32 := by omega
  refine bind (c.launch s sp (v.ht p) p.xmssSigBytes i x T L p.hp (v.total p) pc w (by omega)
    e.hi le b (by omega) ii ht hl hp (e.wr (by omega) (by omega)) r.hp r.span) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,t1,t8,t9,k,mt⟩
  obtain ⟨f,ra,ts,tt,ti⟩ := stackArgs v s.mem (by omega : 40 ≤ sp) ii ht g.after.1
  rw [← mt] at f ra ts tt ti
  have te := e.pass f rt (by simp [pushed] <;> omega)
  have ready := xmssInputs g pr te (pushFree lo f pool) budget hi ht hl le
  have sz := g.room.1
  have fs : sp-32-v.r.frame+v.r.frame=sp-32 := by omega
  have q : Recovery.In v.r t (v.args sp p i x T L) (sp+v.node) := by
    refine ⟨?_,t7,?_,?_,t1,?_,t9,?_,?_,?_⟩
    · simp only [fs,show sp-32-8=sp-40 by omega];exact t4
    · rw [t6];simp only [BitVec.toNat_ofNat];omega
    · rw [t2];simp only [BitVec.toNat_ofNat];omega
    · rw [pr.len g];exact t8
    · simp only [fs];exact ts
    · simp only [fs,show sp-32+8=sp-24 by omega];exact tt
    · simp only [fs,show sp-32+16=sp-16 by omega];exact ti
  have ra' : t.mem.readLE ((v.args sp p i x T L).sp+v.r.frame-8) 8 = v.back := by
    simpa only [V.args,fs,show sp-32-8=sp-40 by omega] using ra
  refine (c.recov.correct p (pr.recov g) rfl ready tp q v.back ra' g.after.1).mono ?_
  rintro u ⟨u4,sv,fu,pu,out⟩
  refine ⟨by simpa only [V.args,fs] using u4,c.preserve k sv,shaped g lo f fu,pu,?_⟩
  simp only [V.args,pr.len g,g.width] at out
  rw [bytes_frame f (v.ht p+x) p.xmssSigBytes (by simp [pushed] <;> omega),
    bytes_frame f (sp+v.node) v.n (by simp [pushed] <;> omega),
    bytes_frame f seed v.n (by simp [pushed] <;> omega)] at out
  simpa only [V.parent,V.block,Spec.xmssPkFromSig,Recovery.Args.address,V.args,
    Spec.Adrs.setTypeAndClear] using out

end Verify
end HarnessX86.Process
