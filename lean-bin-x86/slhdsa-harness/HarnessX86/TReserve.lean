import HarnessX86.TCheck
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

abbrev Held (v : H) (sp origin credit ptr cap off : Nat) (m : Memory) (xs : Bytes) :=
  Append.Held m (sp+v.vec) origin credit ptr cap off xs

def Cached (v : H) (sp ptr : Nat) (m : Memory) := v.n=32 → m.readLE (sp+v.cache) 8=ptr

structure Reserve (v : H) : Prop where
  layout : Layout v
  test : Check v
  resize : Grown v
  ptr : v.n≠32 → v.cache=v.vec+8

theorem reserve16 : Reserve h16 := ⟨layout16,check16,grown16,by decide⟩
theorem reserve24 : Reserve h24 := ⟨layout24,check24,grown24,by decide⟩
theorem reserve32 : Reserve h32 := ⟨layout32,check32,grown32,by decide⟩

variable {src n : Nat}

def free (ptr cap src n : Nat) := ptr+cap≤src ∨ src+n≤ptr

theorem Reserve.run (c : Reserve v) (pc : s.rip=BitVec.ofNat 64 v.test)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (sz : s.regs v.lr=BitVec.ofNat 64 n)
    (pre : carried v s xs.length) (e : SignF.Space v.s sp s.mem)
    (b : Held v sp origin credit ptr cap off s.mem xs) (cache : Cached v sp ptr s.mem)
    (size : 8≤n ∧ n≤2432) (before : src+n≤Arena.base+off) (away : 0<cap → ptr+cap≤src)
    (budget : origin+credit+4*(xs.length+n)≤limit) :
    ReachesRet image (BitVec.ofNat 64 v.move) s fun t =>
      saved s t ∧ t.regs 4=BitVec.ofNat 64 sp ∧ t.regs v.old=BitVec.ofNat 64 xs.length ∧
      MemFrame s.mem t.mem (growArea v sp off) ∧ ∃ pt ct last,
        Append.Pending t.mem (sp+v.vec) origin credit pt ct last xs n ∧
        t.mem.readLE (sp+v.cache) 8=pt ∧ free pt ct src n := by
  have l := c.layout
  have lo := e.lo
  have hi := e.hi
  have := l.stack
  obtain ⟨got,eq,edge,_⟩ := Append.consts
  have p := b.pool.free
  have fit := b.vec.fits
  refine chain (c.test s sp xs.length cap n pc h4 sz pre fit b.size size.1 size.2
    (by omega) hi (e.wr (by omega) (by omega)) b.vec.head b.vec.len) ?_
  rintro t tp ⟨sv,post⟩
  by_cases need : cap < xs.length+n
  case neg =>
    rw [ite_eq_right need] at tp post
    obtain ⟨t4,tl,mt⟩ := post
    refine ReachesRet.done tp ⟨sv,t4,tl,by rw [mt];exact MemFrame.refl _ _,ptr,cap,off,
      by rw [mt];exact b.fast (by omega) (by omega),?_,.inl (away (by omega))⟩
    rw [mt]
    by_cases is32 : v.n=32
    · exact cache is32
    rw [c.ptr is32,← Nat.add_assoc];exact b.vec.pointer
  rw [ite_eq_left need] at tp post
  obtain ⟨t4,t7,arg,mt⟩ := post
  have ft : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [mt];exact (memFrame_writeLE' ..).mono (by simp;intros;omega)
  have vt := b.pass ft (by simp <;> omega)
    (fun pos => by have := b.range pos;simp;omega)
    (b.pool.pass ft (by simp <;> omega) (by simp <;> omega))
  have ret := l.ret.2.2
  refine chain (Append.resize vt need size.1 budget tp t4 t7 arg (by omega) (by omega) (by omega)
    (by rw [ft.accessible];exact e.wr (by omega) (by omega))
    (by rw [ft.accessible];exact e.wr (by omega) (by omega)) ret
    (by rw [mt,readLE_writeLE_self];omega)) ?_
  rintro u up ⟨u4,su,fu,pu⟩
  refine (c.resize u sp _ _ up u4 hi
    (by rw [fu.accessible,ft.accessible];exact e.wr (by omega) (by omega))
    pu.vec.pointer pu.vec.len).mono ?_
  rintro w ⟨sw,w4,wl,mw⟩
  have f0 := ft.trans fu (rs'' := growArea v sp off) (by simp [growArea,Append.grown];intros;omega)
  refine ⟨(sv.trans su).trans sw,w4,wl,?_,Arena.base+off,Append.alloc cap xs.length n,
    off+Append.alloc cap xs.length n,?_,?_,.inr before⟩
  · rw [mw,cacheM]
    split
    · exact memFrame_write_in f0 _ _ _ (by simp [growArea];intros;omega)
    · exact f0
  · rw [mw,cacheM]
    split
    next is32 =>
      have fw := memFrame_writeLE' u.mem (sp+v.cache) 8 (Arena.base+off)
      have := l.cache is32
      have := pu.fits
      have := pu.vec.right pu.pool (by omega)
      exact pu.pass fw (by simp <;> omega) (by simp <;> omega)
        (pu.pool.pass fw (by simp <;> omega) (by simp <;> omega))
    · exact pu
  · rw [mw,cacheM]
    split
    · rw [readLE_writeLE_self];omega
    next ne => rw [c.ptr ne,← Nat.add_assoc];exact pu.vec.pointer

end SignHT
end HarnessX86.Process
