import HarnessX86.CLookup
import HarnessX86.COutput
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

def item (z : Args) (p : Spec.Params) (sk pk : Bytes) (ds : List Nat) (i : Nat) :=
  value p z (secret z p sk pk i) pk i ds[i]!

theorem itemLen (fam : p.family=.shake) : (item z p sk pk ds i).length=p.n :=
  Recovery.chainLength p fam _ (by simp only [secret,Spec.PRF,fam,Spec.shake256_length]) _ _ _ _

theorem Body.itemOk (c : Body r) (fam : p.family=.shake) (w : p.n=r.n)
    (e : Env r z s.mem origin dp ds pk sk) (pc : s.rip=BitVec.ofNat 64 r.row)
    (u : Row r z s i) (h6 : s.regs 6=BitVec.ofNat 64 len) (il : i<r.wlen) (ln : len<2^47) :
    ReachesRet image (BitVec.ofNat 64 r.v.chain.pc) s fun t =>
      kept s t ∧ fixed r z t ∧ t.mem.readLE (z.sp+r.v.chain.lk) 8=len ∧
      t.mem.readLE (z.sp+r.spill) 8=i ∧ MemFrame s.mem t.mem (one r z.sp) ∧
      outBytes t.mem (z.sp+r.aa) r.n=item z p sk pk ds i := by
  have m := c.layout
  have l := c.chain.layout
  have lo := e.space.lo
  have ib := Nat.lt_trans il m.turn.2
  have ix : i < ds.length := by rw [e.len];exact il
  let d := ds[i]!
  have hd : d<16 := by
    have le := e.small _ (List.getElem_mem ix)
    unfold d;rw [getElem!_pos ds i ix];omega
  have := e.below
  have := e.top
  have := Append.consts.2.2.1
  refine bind (c.prf fam w e pc u h6 ib ln) ?_
  rintro t tp rt ⟨kt,t0,ti,tz,tl,ft,vt⟩
  have et := e.pass m (subOne (subHead ft)) rt
  refine bind (c.select t z.sp dp i d tp t0.1 ti tz ib hd e.space.hi (by omega)
    (et.space.wr (by omega) (by omega)) (accessible_mono _ et.read (by omega) (by omega))
    et.book.digits (by unfold d;rw [getElem!_pos ds i ix];exact et.values i ix)) ?_
  rintro a ap ra ⟨a4,sv,ma⟩
  obtain ⟨fa,hx,hs,ht⟩ := logFacts m ib hd ma
  have ea := et.pass m (subOne (subLog fa)) ra
  have tag : fixed r z a := ⟨a4,(m.hold t a sv).1.trans t0.2⟩
  refine bind (c.walk fam w ea ap tag ib hd hx ht ((bytes_frame fa _ _ (c.disjoint _)).trans vt)) ?_
  rintro b bp rb ⟨kb,qb,fb,vb⟩
  have eb := spacePass ea.space fb rb
  refine (c.finish b z.sp bp qb.1 eb.al eb.hi (eb.wr (by omega) (by omega))).mono ?_
  rintro f ⟨sf,f4,mf⟩
  obtain ⟨_,_,_,lk,lk',is',_,_⟩ := m.ranges z.sp
  have ff : MemFrame a.mem f.mem (work r z.sp) := by
    rw [mf];have := l.width
    exact fb.trans (copy_frame ..) (by simp [work,scratch,ab];intros;omega)
  have g : MemFrame s.mem a.mem (one r z.sp) :=
    (subHead ft).trans (subLog fa) (fun _ _ o => ⟨o,o⟩)
  refine ⟨((kt.trans ⟨sv.r3,sv.r15⟩).trans kb).trans ⟨sf.r3,sf.r15⟩,
    ⟨f4.trans qb.1,(m.hold _ _ sf).1.trans qb.2⟩,
    (ff.readLE _ _ lk').trans ((fa.readLE _ _ lk).trans tl),(ff.readLE _ _ is').trans hs,
    g.trans ff (by simp [one,work,scratch,ab] <;> intros <;> omega),?_⟩
  rw [mf,copy_out]
  exact vb

end SignChain
end HarnessX86.Process
