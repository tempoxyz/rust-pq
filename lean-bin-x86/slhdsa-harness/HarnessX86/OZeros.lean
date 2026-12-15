import HarnessX86.OInsert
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

def untilGap (q : Kind) (n : Nat) := (q.gap+q.b-n%q.b)%q.b

theorem zeroCase (h : Real q) (n : Nat) : untilGap q n=0 ↔ n%q.b=q.gap := by
  rcases h with rfl|rfl <;> simp [untilGap,Kind.gap,short,long] <;> omega

theorem nextGap (h : Real q) (eq : untilGap q n=k+1) :
    n%q.b≠q.gap ∧ untilGap q (n+1)=k := by
  rcases h with rfl|rfl <;> simp [untilGap,Kind.gap,short,long] at eq ⊢ <;> omega

theorem zerosLeft (h : Real q) (d : z.rem<q.b) : untilGap q (z.rem+1)=q.zeros z := by
  rcases h with rfl|rfl <;> simp [untilGap,Kind.zeros,Kind.gap,short,long] at d ⊢ <;> omega

def ended (q : Kind) (z : Job) (t0 u : State) (n : Nat) :=
  u.regs 4=BitVec.ofNat 64 z.sp ∧ u.regs q.ti=BitVec.ofNat 64 n ∧ marked q z t0 u

theorem zeros (h : Real q) (k : Nat) (e : Space q z s.mem) (b : data q z s.mem ptr cap off xs 0)
    (size : xs.length+k≤256) (needed : untilGap q xs.length=k)
    (pc : s.rip=BitVec.ofNat 64 (next q true xs.length))
    (st : written q z t0 s cap xs.length true) (bk : backup q z t0 s.mem)
    (sum : tally q z s.mem z.sum) :
    ReachesRet image (BitVec.ofNat 64 q.tail) s fun t =>
      MemFrame s.mem t.mem (side q z) ∧ ended q z t0 t (xs.length+k) ∧
      ∃ ptr' cap' off', data q z t.mem ptr' cap' off' (xs++List.replicate k 0#8) 0 := by
  induction k generalizing s ptr cap off xs with
  | zero =>
    rw [next,ite_eq_left ((zeroCase h _).mp needed)] at pc
    refine ReachesRet.done pc ⟨MemFrame.refl _ _,⟨st.1,st.2.1,st.2.2.1⟩,ptr,cap,off,?_⟩
    simpa using b
  | succ k ih =>
    obtain ⟨ne,rem⟩ := nextGap h needed
    rw [next,ite_eq_right ne] at pc
    obtain ⟨aux,h0⟩ := st.2.2.2 rfl
    have cond : Have q z t0 s ptr cap xs.length true := ⟨st.1,st.2.1,st.2.2.1,aux,h0⟩
    refine chain (insert (pad:=true) h e b (by omega) false pc h0 cond bk sum) ?_
    rintro t tp ⟨ft,p,c,o,v,wt⟩
    have sz : (pushed xs true).length=xs.length+1 := by simp [pushed]
    refine (ih (e.pass ft) v (by omega) (by rw [sz,rem]) (by rw [sz];exact tp)
      (by rw [sz];exact wt) (backup.pass h bk e ft) (tally.pass h sum e ft)).mono ?_
    rintro u ⟨fu,r,p',c',o',b'⟩
    rw [show (pushed xs true).length+k=xs.length+(k+1) by omega] at r
    refine ⟨ft.trans fu (fun _ _ out => ⟨out,out⟩),r,p',c',o',?_⟩
    rw [List.replicate_succ]
    simpa [pushed] using b'

end Sha.Tail
end HarnessX86.Process
