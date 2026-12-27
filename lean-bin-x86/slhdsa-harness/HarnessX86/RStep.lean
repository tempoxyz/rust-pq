import HarnessX86.RRead
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

theorem Step.tail (h : Step r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 r.copy2) (pos : s.mem.readLE (z.sp+r.aa+200) 8 = r.n+32+r.n) :
    ReachesRet image (BitVec.ofNat 64 r.perm) s fun t =>
      stable s t ∧ MemFrame s.mem t.mem (stepWrites r z.sp) ∧
      lanesAt t.mem (z.sp+r.aa) = Spec.Keccak.finalize (sponge s.mem (z.sp+r.aa)) := by
  have l := h.layout
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  have tmp := l.tmp
  refine bind (h.zero s z.sp pc c.stack al (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨regs,ft⟩
  have et := e.pass ft rt (by simp;omega)
  have eq := sponge_frame ft (z.sp+r.aa) (by simp;omega)
  have hm : t.mem.readLE (z.sp+r.aa+200) 8 = r.n+32+r.n := (congrArg Prod.snd eq).trans pos
  refine chain (h.pad t z.sp tp (by rw [regs,c.stack]) (by rw [regs,c.ar]) (by omega)
    (by omega) (et.wr (by omega) (by omega)) hm) ?_
  rintro u up ⟨u4,u7,su,mu⟩
  refine (pad_call t u z.sp (z.sp+r.aa) _ r.perm up u4 u7 mu l.result (.inr l.low)
    (by omega) (by omega) (by omega) (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega))
    et.const.data (by omega) hm).mono ?_
  rintro v ⟨v4,sv,fv,ev⟩
  have k := stable.ret (su.trans sv) (v4.trans (by rw [regs,c.stack]))
  rw [eq] at ev
  exact ⟨by unfold stable at k;rw [regs] at k;exact k,ft.trans fv (by simp [stepWrites,ab];intros;omega),ev⟩

theorem Step.run (h : Step r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 r.body) (rj : s.regs r.jr = BitVec.ofNat 64 j)
    (hi : i < 256) (hj : j < 15) (b : Fields r z s.mem i) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=15 then r.done else r.body)) s fun t =>
      Core r z t i ∧ t.regs r.jr = BitVec.ofNat 64 (j+1) ∧
      MemFrame s.mem t.mem (stepWrites r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n = Spec.shake256 (chainInput r z i j s.mem) r.n := by
  have l := h.layout
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  obtain ⟨src,get,update⟩ := h.deliver
  refine bind (h.ready e c pc rj hi hj b) ?_
  rintro t tp rt ⟨kt,ft,it,pt⟩
  refine chain (h.tail (e.ab ft rt) (c.pass h.live kt) tp pt) ?_
  rintro u up ⟨ku,fu,eu⟩
  have k := kt.trans ku
  have f := ft.trans fu (rs'' := stepWrites r z.sp) (by simp [stepWrites,ab];intros;omega)
  have su : s.mem.accessible z.sp r.acc true := e.wr (by omega) (by omega)
  refine chain (get u z.sp up (k.2.1.trans c.stack) (by omega) (by rw [f.accessible];exact su)) ?_
  rintro v vp ⟨kv,fv,ev⟩
  have k' := k.trans kv
  have f' := f.trans fv (rs'' := stepWrites r z.sp) (by simp [stepWrites,ab];intros;omega)
  refine (update v z.sp j vp (k'.2.1.trans c.stack) ((k'.index h.live).trans rj) hj al
    (by omega) (by rw [f'.accessible];exact su)).mono ?_
  rintro w ⟨kw,wj,mw⟩
  refine ⟨(c.pass h.live k').keep h.live kw,wj,?_,?_⟩
  · rw [mw];exact f'.trans (copy_frame ..) (by simp [stepWrites,ab];intros;omega)
  · rw [mw,copy_out,ev,Spec.shake256]
    rw [← it,← eu,squeeze_get _ _ _ _ (by omega),Nat.add_zero]

end Recovery
end HarnessX86.Process
