import HarnessX86.PTail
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

def Code.low (c : Code) := if c.n=24 then 4 else 16
def Code.high (c : Code) := if c.n=24 then 36 else 48
def Code.lock (c : Code) := if c.n=16 then 72 else if c.n=24 then 48 else 64
def Code.pos (c : Code) := if c.n=16 then 8 else if c.n=24 then 88 else 104

/-- Each pass may write the local scratch, but cannot change the
cached eight IV words or the four saved slice parameters. -/
def Code.scratch (c : Code) (sp : Nat) :=
  [(sp-8,sp+c.low),(sp+c.high,sp+c.lock),(sp+c.lock+32,sp+c.acc)]

def Tracker (c : Code) (z : Batch) (m : Memory) (j : Nat) :=
  m.readLE (z.sp+c.pos) 8=j ∧ m.readLE (z.sp+c.after) 8=z.atBlock j

structure Book (c : Code) (z : Batch) (m : Memory) (v : List Word) : Prop where
  key : Keys c m z.sp v
  args : Args c z m

theorem from_hot (h : Real c) (f : MemFrame m m1 (c.hot sp)) : MemFrame m m1 (c.scratch sp) := by
  refine f.mono ?_
  rcases h with rfl|rfl|rfl <;>
    simp [Code.scratch,Code.hot,Code.low,Code.high,Code.lock,Code.metaAt,Code.o,
      b16,b24,b32,sch20a750,sch210b30,sch2172c0] <;> intros <;> omega

theorem Tracker.hot (e : Tracker c z m j) (h : Real c) (f : MemFrame m m1 (c.hot z.sp)) :
    Tracker c z m1 j := by
  unfold Tracker at *
  rcases h with rfl|rfl|rfl
  all_goals
    simp [Code.pos,b16,b24,b32] at e ⊢
    repeat rw [f.readLE _ _ (by simp [Code.hot,Code.metaAt,Code.o,b16,b24,b32,
      sch20a750,sch210b30,sch2172c0] <;> omega)]
    exact e

theorem Book.outside (e : Book c z m v) (h : Real c) (f : MemFrame m m1 rs)
    (keys : Outside (z.sp+c.low) (c.high-c.low) rs)
    (args : Outside (z.sp+c.lock) 32 rs) : Book c z m1 v := by
  constructor
  · have fit : ∀ j, j<8 → c.low≤c.keyAt j ∧ c.keyAt j+4≤c.high := by
      rcases h with rfl|rfl|rfl <;> decide
    intro i hi
    have := fit i hi
    rw [f.readLE _ _ (keys.of_sub (by omega) (by omega)),e.key i hi]
  · have a := e.args
    rcases h with rfl|rfl|rfl
    all_goals
      simp [Args,args16,args24,args32,Code.lock,b16,b24,b32] at a args ⊢
      repeat rw [f.readLE _ _ (args.of_sub (by omega) (by omega))]
      exact a

theorem Book.scratch (e : Book c z m v) (h : Real c) (f : MemFrame m m1 (c.scratch z.sp)) :
    Book c z m1 v := by
  refine e.outside h f ?_ ?_ <;> rcases h with rfl|rfl|rfl <;>
    simp [Code.scratch,Code.low,Code.high,Code.lock,b16,b24,b32] <;> omega

theorem Book.block (e : Book c z m v) (h : Real c) (q : Valid z c m) (hj : j<z.total)
    (f : MemFrame m m1 [(z.atBlock j,z.atBlock j+64)]) : Book c z m1 v := by
  have lo : c.low≤c.high ∧ c.high≤c.acc ∧ c.lock+32≤c.acc := by
    rcases h with rfl|rfl|rfl <;> decide
  have ne := q.ne hj
  exact e.outside h f (by simp;omega) (by simp;omega)

theorem Code.fits (h : Real c) :
    c.low≤c.high ∧ c.high≤c.lock ∧ c.lock+32≤c.o ∧ c.o+64≤c.acc := by
  rcases h with rfl|rfl|rfl <;> decide

theorem shrink (h : Real c) (f : MemFrame m m1 (c.scratch sp)) :
    MemFrame m m1 [(sp-8,sp+c.acc)] := by
  have := Code.fits h
  exact f.mono (by simp [Code.scratch];intros;omega)

theorem Valid.localFrame (e : Valid z c m) (h : Real c) (f : MemFrame m m1 (c.scratch z.sp)) :
    Valid z c m1 := by
  have := e.lo
  exact e.pass (shrink h f) (by simp;omega)

end Sha.Portable
end HarnessX86.Process
