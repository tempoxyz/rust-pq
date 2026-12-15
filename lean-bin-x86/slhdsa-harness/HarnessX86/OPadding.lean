import HarnessX86.OZeros
import HarnessX86.OSetUp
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

def tallyArea (q : Kind) (z : Job) :=
  [(z.sp+(if q.b=64 then 32 else 0),z.sp+(if q.b=64 then 40 else 0))]

theorem setup_post (h : Real q) (e : Space q z m) (bk : backup q z t0 m) :
    MemFrame m (tallyMem q z m) (tallyArea q z) ∧
    backup q z t0 (tallyMem q z m) ∧ tally q z (tallyMem q z m) z.sum := by
  rcases h with rfl|rfl
  · have u : z.sum<256^8 := by have := e.numbers;omega
    have f : MemFrame m (tallyMem short z m) [(z.sp+32,z.sp+40)] := memFrame_writeLE' _ _ _ _
    obtain ⟨pr,b,d,c⟩ := And.intro bk.1 (bk.2 rfl)
    refine ⟨f,⟨(f.readLE _ _ ?_).trans pr,fun _ => ⟨(f.readLE _ _ ?_).trans b,
      (f.readLE _ _ ?_).trans d,(f.readLE _ _ ?_).trans c⟩⟩,fun _ => ?_⟩
    all_goals first | (simp [Kind.pre,short];done) | (simp [tallyMem,short,readLE_writeLE_self,Nat.mod_eq_of_lt u];done)
  · exact ⟨MemFrame.refl _ _,bk,fun c => False.elim ((show long.b≠64 by decide) c)⟩

def block (q : Kind) (z : Job) (t0 t : State) (bs : Bytes) :=
  ended q z t0 t bs.length ∧ backup q z t0 t.mem ∧
    ∃ p c o, data q z t.mem p c o bs 0

theorem afterMark (h : Real q) (e : Space q z s.mem) (b : data q z s.mem ptr cap off xs 0)
    (size : xs.length=z.rem+1)
    (pc : s.rip=BitVec.ofNat 64 (next q false xs.length))
    (st : written q z t0 s cap xs.length false) (bk : backup q z t0 s.mem) :
    ReachesRet image (BitVec.ofNat 64 q.tail) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧ block q z t0 t (xs++List.replicate (q.zeros z) 0#8) := by
  have l := shape h
  have req : untilGap q xs.length=q.zeros z := by rw [size,zerosLeft h e.diff]
  by_cases eq : q.zeros z=0
  · rw [eq] at req
    rw [next,ite_eq_left ((zeroCase h _).mp req)] at pc
    rw [eq,List.replicate_zero,List.append_nil]
    exact ReachesRet.done pc ⟨MemFrame.refl _ _,⟨st.1,st.2.1,st.2.2.1⟩,bk,ptr,cap,off,b⟩
  have gap : xs.length%q.b≠q.gap := fun x => eq (req.symm.trans ((zeroCase h _).mpr x))
  rw [next,ite_eq_right gap] at pc
  refine chain (setup h s t0 z xs.length cap pc st b.vec.head e.numbers.2.2.1 e.hi
    (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨r,mt⟩
  have facts := setup_post h e bk
  rw [← mt] at facts
  obtain ⟨f,p,su⟩ := facts
  have bt := keepStack b e f (by rcases h with rfl|rfl <;> simp [tallyArea,Kind.d,short,long] <;> omega)
    (by simp [tallyArea])
  have bound := digits h e.diff
  have sm := l.width
  have sz : xs.length+q.zeros z≤256 := by omega
  refine (zeros h (q.zeros z) (e.pass f) bt sz req (by rw [next,ite_eq_right gap];exact tp) r p su).mono ?_
  rintro u ⟨fu,en,out⟩
  rw [show xs.length+q.zeros z=(xs++List.replicate (q.zeros z) 0#8).length by simp] at en
  refine ⟨f.trans fu ?_,en,backup.pass h p (e.pass f) fu,out⟩
  rcases h with rfl|rfl <;> simp [tallyArea,footprint,side,Kind.d,short,long] <;> intros <;> omega

theorem padding (h : Real q) (e : Space q z s.mem) (b : data q z s.mem ptr cap off xs 0)
    (size : xs.length=z.rem)
    (pc : s.rip=BitVec.ofNat 64 (q.cmp z)) (h0 : s.regs 0=BitVec.ofNat 64 cap)
    (st : Have q z t0 s ptr cap xs.length false) (bk : backup q z t0 s.mem)
    (sum : tally q z s.mem z.used) :
    ReachesRet image (BitVec.ofNat 64 q.tail) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧ block q z t0 t (q.fill z xs) := by
  have := (shape h).width
  have := e.diff
  have pc' : s.rip=BitVec.ofNat 64 (checkPC q false (decide (z.rem=0))) := by
    simpa [checkPC,Kind.cmp] using pc
  refine chain (insert (pad:=false) h e b (by omega) _ pc' h0 st bk sum) ?_
  rintro t tp ⟨ft,p,c,o,v,w⟩
  have sz : (pushed xs false).length=xs.length+1 := by simp [pushed]
  refine (afterMark h (e.pass ft) v (by omega) (by rw [sz];exact tp)
    (by rw [sz];exact w) (backup.pass h bk e ft)).mono ?_
  rintro u ⟨fu,out⟩
  exact ⟨(sideWide h ft).trans fu (fun _ _ a => ⟨a,a⟩),out⟩

end Sha.Tail
end HarnessX86.Process
