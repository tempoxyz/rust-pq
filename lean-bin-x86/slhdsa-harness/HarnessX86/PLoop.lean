import HarnessX86.POne
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

def Code.span (c : Code) (z : Batch) (i : Nat) :=
  [(z.sp-8,z.sp+c.acc),(z.atBlock i,z.atBlock z.total)]

def computed (c : Code) (z : Batch) (m : Memory) (v : List Word) (j : Nat) :=
  transform v c.n (outBytes m (z.atBlock j) 64)
    (m.readLE (z.first+4*j) 4) (m.readLE (z.last+4*j) 4)

theorem computed_pass (q : Valid z c m) (h : i<j) (hj : j<z.total)
    (f : MemFrame m m1 (c.one z i)) :
    computed c z m1 v j = computed c z m v j := by
  have ne := q.ne hj
  have hl := q.firstSp
  have hr := q.lastSp
  have bl := q.firstB
  have br := q.lastB
  unfold Code.frame at hl hr
  unfold computed
  unfold Code.one at f
  unfold Batch.atBlock at f ne ⊢
  rw [bytes_frame f _ _ (by simp;omega),f.readLE _ _ (by simp;omega),f.readLE _ _ (by simp;omega)]

/-- A simultaneous statement for an arbitrary positive number of blocks.
Both counter arrays and all untouched blocks can be reread after each pass. -/
theorem loop (h : Real c) (left : Nat) (hl : 0<left) (n : i+left=z.total)
    (e : Valid z c s.mem) (pc : s.rip=BitVec.ofNat 64 c.outer)
    (r : Outer c z s i) (g : Book c z s.mem v) (w : Warm c s v) :
    ReachesRet image (BitVec.ofNat 64 c.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (c.span z i) ∧
      ∀ j, i≤j → j<z.total → outBytes t.mem (z.atBlock j) 64=computed c z s.mem v j := by
  induction left generalizing i s with
  | zero => omega
  | succ left ih =>
    have hi : i<z.total := by omega
    refine chain (block h e hi pc r g w rfl rfl) ?_
    rintro t tp ⟨rt,wt,gt,f,b⟩
    unfold nextPC at tp
    by_cases last : i+1=z.total
    · rw [ite_eq_left last] at tp
      refine ReachesRet.done tp ⟨rt.1,f.mono ?_,?_⟩
      · simp [Code.span,Code.one,Batch.atBlock];intros;omega
      intro j il jl
      rw [show j=i by omega]
      exact b
    rw [ite_eq_right last] at tp
    have base0 := e.blockLo
    have low := e.lo
    have et := e.pass f (by simp [Code.one,Batch.atBlock];omega)
    refine (ih (by omega) (by omega) et tp rt gt wt).mono ?_
    rintro u ⟨u4,k,bu⟩
    refine ⟨u4,f.trans k (by simp [Code.span,Code.one,Batch.atBlock];intros;omega),?_⟩
    intro j il jl
    by_cases eq : i=j
    · subst j
      have sep := e.ne hi
      rw [bytes_frame k _ _ (by unfold Batch.atBlock at sep;simp [Code.span,Batch.atBlock];omega)]
      exact b
    rw [bu j (by omega) jl,computed_pass e (by omega) jl f]

end Sha.Portable
end HarnessX86.Process
