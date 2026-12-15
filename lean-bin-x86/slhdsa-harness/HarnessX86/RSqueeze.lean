import HarnessX86.RFinal
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

structure After (r : R) (z : Args) (s : State) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 z.sp
  seed : s.regs r.seedR = BitVec.ofNat 64 z.seed
  sig : r.n ≠ 24 → s.regs 14 = BitVec.ofNat 64 z.sig

theorem Core.after (c : Core r z s i) : After r z s :=
  ⟨c.stack,c.seed,fun h => by rw [c.extra,ite_eq_right h]⟩

theorem After.pass (f : Final r) (c : After r z s) (stk : t.regs 4 = BitVec.ofNat 64 z.sp)
    (h : saved s t) : After r z t := by
  refine ⟨stk,?_,fun n => h.r14.trans (c.sig n)⟩
  rw [← c.seed]
  rcases f.index with eq|eq
  · rw [eq,h.r12]
  · rw [eq,h.r15]

def permWrites (r : R) (sp : Nat) := [(sp-248,sp),(sp+r.aa,sp+r.aa+208),(sp+r.tmp,sp+r.tmp+r.n)]

theorem Final.squeeze (f : Final r) (l : Layout r) (e : Space r z s.mem) (v : After r z s)
    (pc : s.rip = BitVec.ofNat 64 r.lastCopy)
    (hm : s.mem.readLE (z.sp+r.aa+200) 8 = lastPos r) :
    ReachesRet image (BitVec.ofNat 64 r.path) s fun w =>
      After r z w ∧ MemFrame s.mem w.mem (permWrites r z.sp) ∧
      outBytes w.mem (z.sp+r.tmp) r.n =
        Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (z.sp+r.aa))) 0 r.n := by
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  have tmp := l.tmp
  have pp : lastPos r < 136 := Nat.mod_lt _ (by decide)
  refine bind (f.zero s z.sp pc v.stack al (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨regs,ft⟩
  have et := e.pass ft rt (by simp;omega)
  have eq := sponge_frame ft (z.sp+r.aa) (by simp;omega)
  have ht : t.mem.readLE (z.sp+r.aa+200) 8 = lastPos r := (congrArg Prod.snd eq).trans hm
  refine chain (f.pad t z.sp tp (by rw [regs,v.stack]) (by omega) (by omega)
    (et.wr (by omega) (by omega)) ht) ?_
  rintro u up ⟨u4,u7,u15,u12,u14,mu⟩
  refine chain (pad_call t u z.sp (z.sp+r.aa) _ r.lastPerm up u4 u7 mu l.finalPc (.inr l.lowFinal)
    (by omega) (by omega) (by omega) (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega))
    et.const.data pp ht) ?_
  rintro j jp ⟨j4,sj,fj,ej⟩
  rw [eq] at ej
  have k : After r z j := by
    refine ⟨j4,?_,fun nn => by rw [sj.r14,u14,regs,v.sig nn]⟩
    rw [← v.seed]
    rcases f.index with hr|hr
    · rw [hr,sj.r12,u12,regs]
    · rw [hr,sj.r15,u15,regs]
  have allF := ft.trans fj (rs'' := permWrites r z.sp) (by simp [permWrites];intros;omega)
  refine (f.out j z.sp jp j4 (by omega) (by rw [allF.accessible];exact e.wr (by omega) (by omega))).mono ?_
  rintro w ⟨w4,wr,w14,mw⟩
  refine ⟨⟨w4,wr.trans k.seed,fun nn => (w14 nn).trans (k.sig nn)⟩,?_,?_⟩
  · rw [mw];exact allF.trans (copy_frame ..) (by simp [permWrites];intros;omega)
  · rw [mw,copy_out,← ej,squeeze_get _ _ _ _ (by omega),Nat.add_zero]

theorem Final.run (f : Final r) (l : Layout r) (e : Space r z s.mem) (v : After r z s)
    (pc : s.rip = BitVec.ofNat 64 r.last)
    (hm : s.mem.readLE (z.sp+r.acc+200) 8 = lastPos r) :
    ReachesRet image (BitVec.ofNat 64 r.path) s fun w =>
      After r z w ∧ MemFrame s.mem w.mem (rowWrites r z.sp) ∧
      outBytes w.mem (z.sp+r.tmp) r.n =
        Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (z.sp+r.acc))) 0 r.n := by
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  refine bind (f.dup s z.sp pc v.stack (by omega) (by omega)
    (e.wr (by omega) (by omega)) e.const.copy) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,st,mt⟩
  refine bind (copy_call s t z.sp (z.sp+r.aa) (z.sp+r.acc) r.lastCopy tp t4 t7 t6 t2 mt
    (by omega) (by omega) l.last (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.rd (by omega) (by omega)) (e.wr (by omega) (by omega))) ?_
  rintro u up ru ⟨u4,su,fu,eu⟩
  have vu := v.pass f u4 (st.trans su)
  have env := e.pass fu (ru.trans rt) (by simp;omega)
  refine (f.squeeze l env vu up ((congrArg Prod.snd eu).trans hm)).mono ?_
  rintro w ⟨vw,fw,ew⟩
  rw [eu] at ew
  exact ⟨vw,fu.trans fw (by simp [rowWrites,laneWrites,permWrites];intros;omega),ew⟩

end Recovery
end HarnessX86.Process
