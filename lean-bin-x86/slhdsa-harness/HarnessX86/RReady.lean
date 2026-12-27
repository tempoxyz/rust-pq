import HarnessX86.RLaunch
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

open Arena

structure StableSlots (r : R) (z : Args) (m : Memory) : Prop where
  book : Book r z m
  pts : Pts r z m
  leaf : m.readLE (z.sp+r.kp) 4 = z.kp

theorem StableSlots.next (h : StableSlots r z m) (l : Layout r) (k : Slots r)
    (f : MemFrame m m1 (rowWrites r z.sp)) : StableSlots r z m1 :=
  ⟨h.book.rows k f,h.pts.pass (respect l k f) (by simp [stackPart,R.frame];omega),
    (f.readLE _ _ (k.keep z.sp).2.2.2.2.2.2.1).trans h.leaf⟩

def seedBytes (r : R) (z : Args) (m : Memory) := outBytes m z.seed r.n
def wSig (r : R) (z : Args) (m : Memory) := outBytes m z.sig (r.count*r.n)

theorem Front.openLoop (c : Front r) (typ : r.n=16 ∨ r.n=24 ∨ r.n=32) (e : Inputs r z s.mem off a)
    (pc : s.rip = BitVec.ofNat 64 r.pc) (h : In r s z a) :
    ReachesRet image (BitVec.ofNat 64 r.head) s fun t =>
      Ready r z t 0 ∧ StableSlots r z t.mem ∧ spillAt r z s t.mem ∧
      MemFrame s.mem t.mem (inner r z.sp off) ∧
      (∃ last, off ≤ last ∧ last ≤ off+3072 ∧ Pool t.mem last) ∧
      (∃ ptr, Static r z t.mem ptr (Digits.digits (outBytes s.mem a r.n)) (seedBytes r z s.mem) (wSig r z s.mem)) ∧
      t.mem.readLE (z.sp+r.acc+200) 8 = r.n+32 ∧
      sponge t.mem (z.sp+r.acc) = mix (seedBytes r z s.mem ++ (Spec.wotsPkAdrs z.address).bytes) := by
  have l := c.loop.layout
  have k := c.loop.protectedSlots
  have lo := e.space.lo
  have hi := e.space.hi
  have ab := l.above
  have g := l.between
  have n := l.size
  have fr : r.frame = r.acc+264 := rfl
  have sb := sized l e.height.2
  obtain ⟨_,got,bot⟩ := codeLo
  refine bind (c.start.call l k e pc h) ?_
  rintro t tp rt ⟨t4,et,bt,jt,st,ft,last,q,lb,ub,pool,dt⟩
  have te := e.space.inner ft rt
  refine bind (c.absorb te tp t4 et bt jt dt) ?_
  rintro u up ru ⟨u4,eu,bu,ju,du,kp,fu,pos,out⟩
  have addr := du.bd
  have small : cursor < 2^47 := by decide
  have ht := e.height.2
  refine (c.init u z q up u4 eu ht (by omega) hi
    ((fu.accessible _ _ _).trans (te.wr (by omega) (by omega))) te.tree te.layer te.kp
    bu ju kp du.pointer du.len).mono ?_
  rintro w ⟨cw,i16,i24,i32,mw⟩
  have hw := c.ok u.mem z q (by omega) ht bu kp
  rw [← mw] at hw
  have f := fu.trans hw.frame (rs'' := stackPart r z.sp) (by simp [stackPart];intros;omega)
  have ff := ft.trans f (rs'' := inner r z.sp off) (by simp [stackPart,inner];intros;omega)
  have dig := du.toDigData.pass lo (hw.frame.mono (by simp [stackPart];intros;omega))
  have wh := (hw.frame.readLE (z.sp+r.acc+200) 8 (by simp;omega)).trans pos
  have se := e.sig.1
  have sh := e.sigTop
  have ra := e.seed.out
  have idx : Index r w z.sp z.sig 0 (r.count+z.hp) := by
    unfold Index
    split
    next h16 => exact ⟨i16 h16,by rw [cw.extra,ite_eq_right (by omega : r.n ≠ 24)],hw.blocks⟩
    split
    next h24 => exact ⟨by rw [cw.extra,ite_eq_left h24],i24 h24,hw.book.sig h24⟩
    next hn =>
      exact ⟨(i32 (by omega)).1,(i32 (by omega)).2,by rw [cw.extra,ite_eq_right hn]⟩
  refine ⟨⟨cw,idx,by omega⟩,⟨hw.book,ju.pass hw.frame (by simp;omega),hw.kp⟩,
    slots.frame st f (by simp [stackPart,pushes]),ff,
    ⟨last,lb,ub,pool.pass f (by simp [stackPart];omega) (by simp [stackPart];omega)⟩,
    ⟨q,⟨hw.pre,hw.digits,hw.len,hw.blocks,hw.book.sig,dig.vals,dig.length,dig.small,dig.rd,dig.bd,
    (ff.accessible _ _ _).trans (accessible_mono _ e.sigRd (by omega) (by omega)),by omega,by omega,
      bytes_frame ff _ _ (e.sig.out.of_sub (by omega) (by omega)),bytes_frame ff _ _ ra,sb.1⟩⟩,wh,?_⟩
  rw [sponge_frame hw.frame _ (by simp;omega),out,bytes_frame ft _ _ ra];rfl

end Recovery
end HarnessX86.Process
