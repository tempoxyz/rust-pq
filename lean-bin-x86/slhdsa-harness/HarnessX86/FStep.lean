import HarnessX86.FState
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

def trail (f : F) (z : Args) (m : Memory) (a : Nat) :=
  outBytes m (z.sig+a*f.n) (z.a*f.n)

theorem Walk.offset (d : Walk f z m a) (lt : h < z.a) :
    (a+h)*f.n+f.n ≤ z.len ∧ (a+h < 525) := by
  have hi := d.space.enough
  have small := d.space.small
  have c := d.cut
  have b := Nat.mul_le_mul_right f.n (show a+h+1 ≤ z.k*(z.a+1) by omega)
  rw [Nat.succ_mul] at b
  unfold F.total at hi
  omega

theorem piece (lt : h < z.a) (prof : Profile f p z) :
    outBytes m (z.sig+(a+h)*f.n) f.n = Spec.block p (trail f z m a) h := by
  have su := Nat.mul_le_mul_right f.n lt
  rw [Nat.succ_mul] at su
  rw [Spec.block,prof.width,trail,← out_drop _ _ _ _ (by omega),← out_take _ _ _ _ (by omega),
    Nat.add_mul,Nat.add_assoc]

theorem Path.parent (b : Path f) (d : Walk f z s.mem a) (c : Core f z s)
    (pc : s.rip = BitVec.ofNat 64 f.climb) (vh : s.regs f.hreg = BitVec.ofNat 64 h)
    (jj : s.regs 15 = BitVec.ofNat 64 j) (lt : h < z.a) (jb : j < 2^32)
    (prof : Profile f p z) :
    ReachesRet image (BitVec.ofNat 64 f.up) s fun t =>
      Core f z t ∧ t.regs 14 = BitVec.ofNat 64 (j/2) ∧ MemFrame s.mem t.mem (climbAreas f z.sp) ∧
      t.mem.readLE (z.sp+8) 8 = h+1 ∧
      outBytes t.mem (z.sp+f.tmp) f.n =
        Spec.H p (outBytes s.mem z.seed f.n) {z.address with word2:=h+1,word3:=j/2}
          (Auth.pair j (outBytes s.mem (z.sp+f.x) f.n) (Spec.block p (trail f z s.mem a) h)) := by
  have g := b.layout
  have e := d.space
  have := e.lo
  have := e.hi
  have := e.a
  have := e.sigAway
  have := e.seedAway
  have := g.xy
  have := g.be
  have := g.above
  have := g.between
  have := g.tmp
  have := g.apart
  have := g.along
  have fr : f.frame=f.acc+264 := rfl
  obtain ⟨sz,ub⟩ := d.offset lt
  refine bind (b.load s z.sp z.sig z.len a h pc c.stack vh d.start d.sig d.len ub sz e.sigTop
    e.align (by omega) (by omega) (e.wr (by omega) (by omega)) (accessible_mono _ e.sig (by omega) (by omega))) ?_
  rintro t tp rt ⟨st,t4,th,mt⟩
  have ft : MemFrame s.mem t.mem [(z.sp+f.y,z.sp+f.y+f.n)] := by rw [mt];exact copy_frame ..
  have ft' : MemFrame s.mem t.mem (climbAreas f z.sp) := ft.mono (by simp [climbAreas];intros;omega)
  have dt := d.pass g b.places ft' rt
  have ct := c.saved g st (t4.trans c.stack)
  obtain ⟨l,r,br⟩ := b.branch
  refine (br.run dt.space ct tp (th.trans vh) (st.r15.trans jj) dt.fixed (by omega) jb prof).mono ?_
  rintro u ⟨cu,u14,fu,uh,out⟩
  refine ⟨cu,u14,ft.trans fu (fun _ _ o => ⟨⟨o.2.2.1,trivial⟩,⟨o.1,o.2.2.2⟩⟩),uh,out.trans ?_⟩
  rw [bytes_frame ft z.seed f.n (by simp;omega),
      bytes_frame ft (z.sp+f.x) f.n (by simp;omega),mt,copy_out,piece lt prof]

theorem Path.step (b : Path f) (d : Walk f z s.mem a) (c : Core f z s)
    (pc : s.rip = BitVec.ofNat 64 f.climb) (vh : s.regs f.hreg = BitVec.ofNat 64 h)
    (jj : s.regs 15 = BitVec.ofNat 64 j) (lt : h < z.a) (jb : j < 2^32)
    (prof : Profile f p z) :
    ReachesRet image (BitVec.ofNat 64 (if h+1=z.a then f.preFold else f.climb)) s fun t =>
      Core f z t ∧ t.regs 15 = BitVec.ofNat 64 (j/2) ∧ t.regs f.hreg = BitVec.ofNat 64 (h+1) ∧
      MemFrame s.mem t.mem (climbAreas f z.sp) ∧
      outBytes t.mem (z.sp+f.x) f.n =
        Spec.H p (outBytes s.mem z.seed f.n) {z.address with word2:=h+1,word3:=j/2}
          (Auth.pair j (outBytes s.mem (z.sp+f.x) f.n) (Spec.block p (trail f z s.mem a) h)) := by
  have g := b.layout
  have e := d.space
  have hi := e.hi
  have fr : f.frame=f.acc+264 := rfl
  obtain ⟨y,mv,tail⟩ := b.move
  refine chain (b.parent d c pc vh jj lt jb prof) ?_
  rintro t tp ⟨ct,t14,ft,th,vt⟩
  refine chain (mv t z.sp tp ct.stack e.align (by omega)
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega)))) ?_
  rintro u up ⟨su,u4,mu⟩
  have fu : MemFrame t.mem u.mem [(z.sp+f.x,z.sp+f.x+f.n)] := by rw [mu];exact copy_frame ..
  have ff := ft.trans fu (rs'' := climbAreas f z.sp) (fun _ _ o => ⟨o,⟨o.2.1,trivial⟩⟩)
  have cu := ct.saved g su (u4.trans ct.stack)
  have := g.low
  have := g.along
  refine (tail u z.sp (j/2) (h+1) z.a up cu.stack (su.r14.trans t14) (by omega) lt e.a.2
    (by omega) ((ff.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((fu.readLE _ _ (by simp;omega)).trans th)
    ((ff.readLE _ _ (b.places.walk z.sp).2.1).trans d.size)).mono ?_
  rintro w ⟨kw,w15,wh,mw⟩
  exact ⟨cu.pass g kw (Or.inr rfl),w15,wh,by rw [mw];exact ff,by rw [mw,mu,copy_out,vt]⟩

end Forest
end HarnessX86.Process
