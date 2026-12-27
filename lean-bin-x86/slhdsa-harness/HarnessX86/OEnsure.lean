import HarnessX86.OGrowOne
import HarnessX86.OTest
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

variable {pad : Bool}

theorem Have.same (h : Have q z t0 s ptr cap n pad) (g : t.regs=s.regs) :
    Have q z t0 t ptr cap n pad := by
  simpa only [Have,marked,extraRegs,live,savedT,saved,g] using h

theorem Have.aux (h : Have q z t0 s ptr cap n pad) :
    savedT q z t0 s (subtotal z pad) ∧ extraRegs q z s pad := by
  cases pad
  · exact ⟨h.2.2.1.1,fun _ h => by contradiction⟩
  · exact ⟨h.2.2.1.1.1,h.2.2.2.1⟩

theorem one (h : Real q) (e : Space q z s.mem) (b : data q z s.mem ptr cap off xs 0)
    (size : xs.length<256) (b0 : Bool)
    (pc : s.rip=BitVec.ofNat 64 (checkPC q pad b0)) (h0 : s.regs 0=BitVec.ofNat 64 cap)
    (st : Have q z t0 s ptr cap xs.length pad) (bk : backup q z t0 s.mem)
    (sum : tally q z s.mem (subtotal z pad)) :
    ReachesRet image (BitVec.ofNat 64 (afterPC q pad)) s fun t =>
      MemFrame s.mem t.mem (side q z) ∧
      ∃ ptr' cap' off', data q z t.mem ptr' cap' off' xs 1 ∧ Have q z t0 t ptr' cap' xs.length pad := by
  have le := b.vec.fits
  have ca := b.size
  refine chain (test h pad b0 s xs.length cap pc st.2.1 h0 le (by omega)) ?_
  rintro t tp ⟨g,m⟩
  have v := st.same g
  by_cases eq : xs.length=cap
  · rw [ite_eq_left eq] at tp
    exact growOne h (by rw [m];exact e) (ptr:=ptr) (off:=off) (by rw [m];exact b)
      eq size tp v.1 v.2.1 v.aux.1 v.aux.2 (by rw [m];exact bk) (by rw [m];exact sum) |>.mono
        (by rintro u ⟨f,w⟩;rw [m] at f;exact ⟨f,w⟩)
  · rw [ite_eq_right eq] at tp
    refine ReachesRet.done tp ?_
    rw [m]
    exact ⟨MemFrame.refl _ _,ptr,cap,off,b.more (by omega),v⟩

end Sha.Tail
end HarnessX86.Process
