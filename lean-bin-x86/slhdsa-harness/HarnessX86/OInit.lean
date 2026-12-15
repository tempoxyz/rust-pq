import HarnessX86.ORequest
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

theorem heads (h : Real q) : Start q ∧ NoneLeft q := by
  rcases h with rfl|rfl
  · exact ⟨start32,empty32⟩
  · exact ⟨start64,empty64⟩

theorem init_ok (h : Real q) (e : Space q z s.mem) (r : enter q z s) (pool : Pool s.mem z.origin) :
    let m := init q z s
    MemFrame s.mem m (footprint q z) ∧ backup q z s m ∧ tally q z m z.used ∧ srcSlot q z m ∧
      data q z m 1 0 z.origin [] 0 := by
  intro m
  have lo := e.lo
  obtain ⟨bot,ce,_,_⟩ := Buffer.floor
  have pv := e.numbers
  have used := e.countOk
  have f : MemFrame s.mem m [(z.sp,z.sp+q.u)] := by
    rcases h with rfl|rfl <;> simp only [m,init,Kind.d,short,long,Nat.reduceEqDiff,ite_true,ite_false]
    · iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
    · iterate 3 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
  have p := pool.pass f (by simp;omega) (by simp;omega)
  refine ⟨?_,?_,?_,?_,Buffer.empty p ?_ ?_ ?_⟩
  · rcases h with rfl|rfl <;> simp only [m,init,Kind.d,short,long,Nat.reduceEqDiff,ite_true,ite_false]
    · iterate 6 apply memFrame_write_in _ _ _ _ (by simp [footprint,Kind.d] <;> intros <;> omega)
      exact MemFrame.refl _ _
    · iterate 3 apply memFrame_write_in _ _ _ _ (by simp [footprint,Kind.d] <;> intros <;> omega)
      exact MemFrame.refl _ _
  all_goals rcases h with rfl|rfl <;> simp [enter,Kind.pre,short,long] at r
  all_goals
    obtain ⟨h4,prev,g⟩ := r
    first
    | (obtain ⟨h2,h1,pa,len,h8,h9⟩ := g
       simp (disch := omega) [backup,tally,srcSlot,m,init,Kind.d,Kind.pre,short,Nat.add_assoc,prev,len,pa,
         readLE_writeLE_disjoint,readLE_writeLE_self,Nat.mod_eq_of_lt (show z.used<256^8 by omega),
         Nat.mod_eq_of_lt (show (s.regs 8).toNat<256^4 from h8),
         Nat.mod_eq_of_lt (show (s.regs 9).toNat<256^4 from h9)])
    | simp (disch := omega) [backup,tally,srcSlot,m,init,Kind.d,Kind.pre,long,prev,readLE_writeLE_disjoint,
        readLE_writeLE_self]

def suffix (z : Job) (m : Memory) := outBytes m z.endPtr z.rem

theorem Space.out (e : Space q z m) (h : Real q) (f : MemFrame m m1 (footprint q z)) :
    suffix z m1=suffix z m := by
  have := e.countOk
  have o := stableInput q z e (shape h) (by rcases h with rfl|rfl <;> decide)
  exact bytes_frame f _ _ (o.of_sub (by unfold Job.endPtr;omega) (by unfold Job.endPtr Job.rem;omega))

def checked (q : Kind) (z : Job) (t0 s : State) (xs : Bytes) :=
  backup q z t0 s.mem ∧ tally q z s.mem z.used ∧
    ∃ ptr cap off, data q z s.mem ptr cap off xs 0 ∧ s.regs 0=BitVec.ofNat 64 cap ∧
      Have q z t0 s ptr cap xs.length false

theorem emptySuffix (h : Real q) (e : Space q z s.mem)
    (pc : s.rip=BitVec.ofNat 64 q.none) (r : front q z t0 s) (bk : backup q z t0 s.mem)
    (sum : tally q z s.mem z.used) (v : data q z s.mem 1 0 z.origin [] 0) (em : z.rem=0) :
    ReachesRet image (BitVec.ofNat 64 q.cmp0) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧ checked q z t0 t (suffix z s.mem) := by
  have lo := e.lo
  obtain ⟨bot,ce,_,_⟩ := Buffer.floor
  have ds := (e.place (shape h)).1
  refine ((heads h).2 s t0 z pc r em e.hi (e.wr (by omega) (by omega))).mono ?_
  rintro t ⟨st,r0,mt⟩
  have f : MemFrame s.mem t.mem [(q.d z+16,q.d z+24)] := by rw [mt];exact memFrame_writeLE' ..
  have g : MemFrame s.mem t.mem (side q z) := f.mono (by simp [side];intros;omega)
  have p := v.pool.pass f (by simp;omega) (by simp;omega)
  rw [show suffix z s.mem=[] by rw [suffix,em];rfl]
  refine ⟨sideWide h g,backup.pass h bk e g,tally.pass h sum e g,1,0,z.origin,
    Buffer.empty p ?_ ?_ ?_,r0,st⟩
  · exact (f.readLE _ _ (by simp)).trans v.vec.head
  · exact (f.readLE _ _ (by simp)).trans v.vec.pointer
  · rw [mt,readLE_writeLE_self]

end Sha.Tail
end HarnessX86.Process
