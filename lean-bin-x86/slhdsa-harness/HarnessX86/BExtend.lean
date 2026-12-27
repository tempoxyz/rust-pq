import HarnessX86.BStorage
import HarnessX86.BGrow
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}

structure Code (q : Site) : Prop where
  layout : Layout q
  sel : Select q
  get : Get q
  shr : Shrink q
  grow : Grow q
  resume : Resume q
  store : Store q

variable {y : Nat}

/-- The rare full-vector branch. The return address, indirect copy, reallocation,
and restored loop state all follow from the linked code. -/
theorem Code.extend (c : Code q) (h : Live q z s.mem md origin off)
    (v : Storage q z s.mem origin ptr cap off ds) (eq : ds.length = cap) (sm : ds.length < 64)
    (pc : s.rip = BitVec.ofNat 64 q.grow) (w : Pending q z s ds.length j b x ptr y) :
    let next := wordEnd off (wordCap cap 0)
    ReachesRet image (BitVec.ofNat 64 q.put) s fun t =>
      Pending q z t ds.length j b x (wordPtr off) y ∧
      Storage q z t.mem origin (wordPtr off) (wordCap cap 0) next ds ∧
      Live q z t.mem md origin next ∧ MemFrame s.mem t.mem (area q z.sp origin) := by
  intro next
  have lo := h.lo
  have hi := h.top
  have ok := c.layout.d
  have live := h.pool
  obtain ⟨got,_,endAt⟩ := bot
  obtain ⟨endOk,r,_⟩ := v.reserve.more ds.length sm eq
  have wlim := wordCost off (wordCap cap 0)
  have lim : Arena.base+limit = cursor := rfl
  have lb := v.reserve.lo
  have bound := v.vec.prior
  refine chain (c.grow s z.sp pc w.1.stack (by omega) (by omega)
    (accessible_mono _ h.stack (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,st,mt⟩
  have ft : MemFrame s.mem t.mem [(z.sp-8,z.sp)] := by
    rw [mt];exact (memFrame_writeLE' ..).mono (by simp;intros;omega)
  have wt : Words t.mem (z.sp+q.d) ptr cap off ds := by
    have w := v.vec
    refine ⟨(ft.readLE _ _ (by simp <;> omega)).trans w.count,(ft.readLE _ _ (by simp <;> omega)).trans w.pointer,
      (ft.readLE _ _ (by simp <;> omega)).trans w.len,?_,w.fits,w.addr,w.prior⟩
    intro i hi
    have := bound (by omega)
    have := live.free
    exact (ft.readLE _ _ (by simp;omega)).trans (w.values i hi)
  refine chain (growWords t .one32 z.sp (z.sp+q.d) ptr cap 0 0 off q.resume ds
    (Or.inl rfl) tp t4 t7 ⟨rfl,rfl⟩ (live.pass ft (by simp;omega) (by simp;omega)) wt
    lo (by omega) (by omega) ((ft.accessible _ _ _).trans h.stack)
    ((ft.accessible _ _ _).trans (h.vec c.layout)) c.layout.ret
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by have := c.layout.ret;omega)]) endOk) ?_
  rintro u up ⟨u4,su,pl,fu,wu⟩
  have cc : cap ≤ wordCap cap 0 := by unfold wordCap;omega
  have f := ft.trans fu (rs'' := area q z.sp origin) (by simp [updated,area];intros;omega)
  have e := h.pass c.layout f lb pl
  refine (c.resume s u z _ j b x ptr y (wordPtr off) up w (st.trans su) u4 e.spill e.valid.a.2 e.top e.wr
    wu.pointer).mono ?_
  rintro a ⟨wa,ma⟩
  exact ⟨wa,by rw [ma];exact ⟨wu,r⟩,by rw [ma];exact e,by rw [ma];exact f⟩

theorem Code.available (c : Code q) (e : Live q z s.mem md origin off)
    (v : Storage q z s.mem origin ptr cap off ds) (sm : ds.length < 64)
    (pc : s.rip = BitVec.ofNat 64 (if ds.length=cap then q.grow else q.put))
    (w : Pending q z s ds.length j b x ptr y) :
    ReachesRet image (BitVec.ofNat 64 q.put) s fun t =>
      ∃ p k o, Pending q z t ds.length j b x p y ∧ Storage q z t.mem origin p k o ds ∧
        Live q z t.mem md origin o ∧ ds.length < k ∧ MemFrame s.mem t.mem (area q z.sp origin) := by
  split at pc
  next eq =>
    refine (c.extend e v eq sm pc w).mono ?_
    rintro u ⟨wu,vu,eu,fu⟩
    exact ⟨_,_,_,wu,vu,eu,(v.reserve.more ds.length sm eq).2.2,fu⟩
  next ne =>
    have le := v.vec.fits
    exact ReachesRet.done pc ⟨ptr,cap,off,w,v,e,by omega,MemFrame.refl _ _⟩

end BaseB
end HarnessX86.Process
