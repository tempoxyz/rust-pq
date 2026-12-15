import HarnessX86.CAbsorb
import HarnessX86.CPull
import HarnessX86.CUpdate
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

structure Code (r : C) : Prop extends Engine r where
  get : Pull r
  update : Update r

theorem code16 : Code c16 := ⟨engine16,pull16,update16⟩
theorem code24 : Code c24 := ⟨engine24,pull24,update24⟩
theorem code32 : Code c32 := ⟨engine32,pull32,update32⟩

theorem Engine.tail (h : Engine r) (e : SignF.Space r.v z.sp s.mem) (c : Core r z s i j)
    (pc : s.rip = BitVec.ofNat 64 r.ba) (pt : s.mem.readLE (z.sp+r.aa+200) 8 = r.n+32+r.n) :
    ReachesRet image (BitVec.ofNat 64 r.perm) s fun t =>
      Stream.Keep r.ix s t ∧ MemFrame s.mem t.mem (scratch r z.sp) ∧
      lanesAt t.mem (z.sp+r.aa) = Spec.Keccak.finalize (sponge s.mem (z.sp+r.aa)) := by
  have l := h.layout
  have := l.width
  have := l.between
  have := l.above
  have := e.hi
  have := e.lo
  refine bind (h.clean s z.sp pc c.stack e.al e.hi (e.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨regs,ft,eq⟩
  have et := spacePass e (r:=r) (ft.mono (by simp [work,scratch,ab] <;> intros <;> omega)) rt
  have hm : t.mem.readLE (z.sp+r.aa+200) 8 = r.n+32+r.n := (congrArg Prod.snd eq).trans pt
  refine chain (h.pad t z.sp tp (by rw [regs,c.stack]) (by rw [regs,c.ar]) (by omega)
    e.hi (et.wr (by omega) (by omega)) hm) ?_
  rintro u up ⟨u4,u7,su,mu⟩
  refine (pad_call t u z.sp (z.sp+r.aa) _ r.perm up u4 u7 mu l.pc.1 l.pc.2
    (by omega) (by omega) (by omega) (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega))
    et.tables.data (by omega) hm).mono ?_
  rintro v ⟨v4,sv,fv,ev⟩
  rw [eq] at ev
  refine ⟨?_,ft.trans fv (by simp [scratch,ab];intros;omega),ev⟩
  intro w a b
  rw [Stream.keepOfSaved (i:=r.ix) (su.trans sv) (v4.trans (by rw [regs,c.stack])) w a b,regs]

theorem Code.step (h : Code r) (e : SignF.Space r.v z.sp s.mem) (c : Core r z s i j)
    (pc : s.rip = BitVec.ofNat 64 r.body) (hi : i<256) (hj : j<d) (hd : d<16) (ht : z.tree<2^64)
    (b : Fields r z s.mem d) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=d then r.done else r.body)) s fun t =>
      kept s t ∧ Core r z t i (j+1) ∧ MemFrame s.mem t.mem (work r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n = Spec.shake256 (message r z i j s.mem) r.n := by
  have l := h.layout
  have := l.width
  refine bind (h.absorb e c pc hi (by omega) ht b) ?_
  rintro t tp rt ⟨kt,ft,it,pt⟩
  refine chain (h.tail (spacePass e (expand ft) rt) (c.pass l kt) tp pt) ?_
  rintro u up ⟨ku,fu,eu⟩
  have k := kt.trans ku
  have f := ft.trans fu (rs'' := scratch r z.sp) (by simp [scratch,ab] <;> intros <;> omega)
  have wr : s.mem.accessible z.sp r.v.save true := e.wr (by omega) (by omega)
  refine chain (h.get u z.sp up (c.pass l k).stack e.hi (by rw [f.accessible];exact wr)) ?_
  rintro v vp ⟨kv,fv,ev⟩
  have ck := c.pass l (k.trans kv)
  have f' := f.trans fv (rs'' := work r z.sp) (by simp [work,scratch,ab] <;> intros <;> omega)
  refine (h.update v z.sp j d vp ck.stack ck.jr hj hd e.al e.hi
    (by rw [f'.accessible];exact wr) (b.pass l f').turns).mono ?_
  rintro w ⟨kw,wj,mw⟩
  refine ⟨(keep l (k.trans kv)).trans ⟨kw _ (by decide) (Ne.symm l.jr.2.2.1),
    kw _ (by decide) (Ne.symm l.jr.2.2.2.1)⟩,ck.inc l kw wj,?_,?_⟩
  · rw [mw];exact f'.trans (copy_frame ..) (by simp [work,scratch,ab] <;> intros <;> omega)
  · rw [mw,copy_out,ev,Spec.shake256,← it,← eu,squeeze_get _ _ _ _ (by omega),Nat.add_zero]

end SignChain
end HarnessX86.Process
