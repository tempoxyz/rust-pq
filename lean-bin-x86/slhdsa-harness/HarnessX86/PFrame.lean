import HarnessX86.PMark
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

def Real (c : Code) := c=b16 ∨ c=b24 ∨ c=b32

theorem Real.compressor (h : Real c) : Compressor c := by
  rcases h with rfl|rfl|rfl
  · exact compressor16
  · exact compressor24
  · exact compressor32

theorem Safe.hot (e : Safe c m sp) (f : MemFrame m m1 (c.hot sp)) :
    Safe c m1 sp := by
  have := e.lo
  exact e.pass f (by simp [Code.hot];omega)

theorem Fixed.hot (g : Fixed c m sp b stop) (h : Real c)
    (f : MemFrame m m1 (c.hot sp)) : Fixed c m1 sp b stop := by
  rcases h with rfl|rfl|rfl
  all_goals
    simp [Fixed,b16,b24,b32,fixed16,fixed24,fixed32] at g ⊢
    simp only [Code.hot,Code.o,Code.metaAt,b16,b24,b32,sch20a750,sch210b30,sch2172c0] at f
    repeat rw [f.readLE _ _ (by simp <;> omega)]
    exact g

theorem Keys.hot (g : Keys c m sp v) (h : Real c)
    (f : MemFrame m m1 (c.hot sp)) : Keys c m1 sp v := by
  have ks : ∀ j, j<8 → (if c.n=24 then 4 else 16) ≤ c.keyAt j ∧
      c.keyAt j+4 ≤ (if c.n=24 then 36 else 48) := by
    rcases h with rfl|rfl|rfl <;> decide
  intro j hj
  have k := ks j hj
  rw [f.readLE _ _ ?_,g _ hj]
  rcases h with rfl|rfl|rfl <;>
    simp [Code.hot,Code.o,Code.metaAt,b16,b24,b32,sch20a750,sch210b30,sch2172c0] at k ⊢ <;> omega

theorem Link.pass (r : Link c sp b s i) (h : Real c)
    (g : stable c.rounds.live s t) (f : MemFrame s.mem t.mem (c.tmp sp)) : Link c sp b t i := by
  have l := h.compressor
  have off := l.offset
  have high : 36≤c.metaAt ∧ c.metaAt≤52 := by rcases l.sizes with e|e|e <;> simp [Code.metaAt,e]
  obtain ⟨⟨a,b',d⟩,p,g0⟩ := r
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [f.readLE _ _ (by simp [Code.tmp];omega),a]
  · rw [f.readLE _ _ (by simp [Code.tmp];omega),b']
  · intro e;rw [f.readLE _ _ (by simp [Code.tmp];omega),d e]
  · intro e;rw [f.readLE _ _ (by simp [Code.tmp];omega),p e]
  · intro e
    obtain ⟨c1,c2⟩ := g0 e
    have li : c.counter∈c.rounds.live ∧ (if c.n=24 then 12 else 5)∈c.rounds.live := by
      rcases h with rfl|rfl|rfl
      · exact False.elim (e rfl)
      all_goals decide
    exact ⟨(g _ li.1).trans c1,(g _ li.2).trans c2⟩

theorem hot_of_tmp (c : Code) : ∀ a n, Outside a n (c.hot sp) → Outside a n (c.tmp sp) := by
  simp only [Code.hot,Code.tmp,Janus.outside_cons,Janus.outside_nil]
  intros a n h
  rcases h with ⟨h1,_,h2,_⟩
  exact ⟨by split at h1 <;> omega,by omega,trivial⟩

end Sha.Portable
end HarnessX86.Process
