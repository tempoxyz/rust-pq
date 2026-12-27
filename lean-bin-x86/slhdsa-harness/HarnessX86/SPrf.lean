import HarnessX86.SRouting
import HarnessX86.SSpec
import HarnessX86.SIndex
import HarnessX86.SSetup
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def addr (z : Args) (x : Nat) :=
  {z.address.setTypeAndClear Spec.FORS_PRF with keypair := z.kp, word3 := x}

theorem prepare (l : Layout v) (e : Env v z m) (hx : x<2^32)
    (mem : m1 = setup v z m i x) :
    MemFrame m m1 (localArea v z.sp) ∧ MemFrame (mark v z m i) m1 (work v z.sp) ∧
    m1.readLE (z.sp-8) 8 = v.secret.pc ∧ adrs m1 (z.sp+v.tmp) = addr z x := by
  have := e.lo
  have bk := e.kp
  have bt := e.tree
  have last := l.one.2.2
  have step : MemFrame m (mark v z m i) (localArea v z.sp) := by
    unfold mark;split
    · apply memFrame_write_in _ _ _ _ (by simp [localArea];intros;omega);exact MemFrame.refl _ _
    · exact MemFrame.refl _ _
  rw [mem];unfold setup
  refine ⟨?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [localArea];intros;omega)
    exact step
  · repeat apply memFrame_write_in _ _ _ _ (by simp [work,callArea];intros;omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self];omega
  · simp only [adrs,addr,Args.address,Spec.Adrs.setTypeAndClear,Spec.FORS_PRF,Spec.Adrs.mk.injEq]
    repeat' apply And.intro
    all_goals
      repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
      all_goals omega

theorem derive (l : Layout v) (b : Routing v) (idx : Index v) (start : Setup v) (c : Node.Code v.node)
    (fam : p.family=.shake) (width : p.n=v.n) (e : Env v z s.mem)
    (pc : s.rip = BitVec.ofNat 64 v.row) (r : Row v z s i ptr len) (hi : i<z.k)
    (d : Nat) (eq : z.ds[i]! = d) :
    ReachesRet image (BitVec.ofNat 64 v.secret.pc) s fun t =>
      Regs v z t ptr len ∧ Tag v t i ∧ Spill v z t.mem i ∧ t.mem.readLE (z.sp+v.digit) 4 = d ∧
      MemFrame s.mem t.mem (localArea v z.sp) ∧ outBytes t.mem (z.sp+v.dest) v.n = choose z p i d := by
  have lo := e.lo
  have top := e.hi
  have := e.len
  have il : i < z.ds.length := by omega
  rw [getElem!_pos z.ds i il] at eq
  have hd := e.small d (eq ▸ List.getElem_mem il)
  have ib : i<35 := Nat.lt_of_lt_of_le hi e.k.2
  have lim := Forest.indexBound z.a i d e.a.2 ib hd
  have := e.below
  have := e.bound
  have := Append.consts.2.2.1
  refine bind (idx s z.sp z.ptr i z.a d pc r.1.1 r.2 ib e.a.1 e.a.2 hd top (by omega)
    (e.toReady.wr (by omega) (by omega)) (accessible_mono _ e.read (by omega) (by omega))
    e.book.a4 e.pointer ((e.values i il).trans eq)) ?_
  rintro t tp rt ⟨t4,k,t2,t0,tm⟩
  have f : MemFrame s.mem t.mem (localArea v z.sp) := by
    rw [tm];apply memFrame_write_in _ _ _ _ (by simp [localArea];intros;omega);exact MemFrame.refl _ _
  have et := e.pass l (smaller f) rt
  refine bind (start z t i _ ptr len tp ⟨r.1.pass b k t4,t2⟩ t0 (by omega) top lim ib e.kp e.tree
    (et.toReady.wr (by omega) (by omega)) et.treeSlot et.leafSlot et.nilSlot) ?_
  rintro u up ru ⟨u4,u7,u6,u2,u1,u3,ur,ut,tag,um⟩
  obtain ⟨fu,fw,ra,adr⟩ := prepare l et lim um
  have eu := et.pass l (smaller fu) ru
  obtain ⟨pkT,skT,_,tmpT,destT,_⟩ := l.slots
  obtain ⟨wh,one⟩ := c.layout.one
  have n := l.width.2.1
  have min : 0x230000 ≤ bssEnd := by decide
  refine (c.one.call (wh.trans n) u z.sp (z.sp+v.dest) (z.sp+v.pk) (z.sp+v.tmp) (z.sp+v.sk)
    (z.sp+v.sk) v.secret.pc up u4 u7 u6 u2 u1 (by simp [one]) ra l.one.2.2
    (by omega) e.al (by omega) (by omega) (eu.toReady.wr (by omega) (by omega))
    (eu.toReady.wr (by omega) (by omega)) eu.tables (eu.toReady.slice (by omega) (by omega))
    (eu.toReady.slice (by omega) (by omega)) (eu.toReady.slice (by omega) (by omega))
    (eu.toReady.slice (by omega) (by omega))).mono ?_
  rintro a ⟨a4,ka,fa,va⟩
  have ff : MemFrame (mark v z t.mem i) a.mem (steps v z.sp z.origin) :=
    fw.trans fa (by simp [steps,work,callArea];intros;omega)
  refine ⟨⟨a4,ka.r3.trans u3,(b.regs u a ka).1.trans ur,ut.pass ka⟩,tag.pass b ka,?_,?_,
    f.trans (fu.trans fa (rs'' := localArea v z.sp) (by simp [localArea];intros;omega))
      (fun _ _ o => ⟨o,o⟩),?_⟩
  · intro n24
    rw [ff.readLE _ _ (b.mark _ _ lo n24),mark,ite_eq_left n24,readLE_writeLE_self];omega
  · rw [ff.readLE _ _ (b.digit _ _ lo),mark]
    split
    · rename_i n24
      have dis := b.disjoint n24
      rw [readLE_writeLE_disjoint _ _ (by omega),tm,readLE_writeLE_self];unfold Forest.index at lim;omega
    · rw [tm,readLE_writeLE_self];unfold Forest.index at lim;omega
  · rw [va,Hash.message,adr,Hash.extra,wh,n,one,ite_eq_right (by decide : false≠true),
      eu.book.sk,eu.book.pk]
    simp only [choose,Spec.forsSkGen,Spec.PRF,fam,width,addr,Args.address]

end SignF
end HarnessX86.Process
