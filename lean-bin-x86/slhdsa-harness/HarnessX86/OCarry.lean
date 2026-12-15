import HarnessX86.OConfig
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

/-- The short variant spills the two caller-saved hash words to two
    32-bit slots. The long variant keeps all eight words above the vector. -/
def backup (q : Kind) (z : Job) (t0 : State) (m : Memory) :=
  m.readLE (z.sp+q.pre) 8=z.prev ∧
  (q.b=64 → m.readLE (z.sp+40) 8=z.len ∧
    m.readLE (z.sp+12) 4=(t0.regs 8).toNat ∧ m.readLE (z.sp+8) 4=(t0.regs 9).toNat)

def tally (q : Kind) (z : Job) (m : Memory) (n : Nat) :=
  q.b=64 → m.readLE (z.sp+32) 8=n

def savedT (q : Kind) (z : Job) (t0 s : State) (n : Nat) :=
  if q.b=64 then saved t0 s else s.regs 14=BitVec.ofNat 64 z.len ∧ s.regs 3=BitVec.ofNat 64 n

def live (q : Kind) (z : Job) (t0 s : State) (n : Nat) :=
  savedT q z t0 s n ∧ (q.b=64 → s.regs 2=BitVec.ofNat 64 z.len ∧ s.regs 8=t0.regs 8 ∧ s.regs 9=t0.regs 9)

def marked (q : Kind) (z : Job) (t0 s : State) :=
  live q z t0 s z.sum ∧
  (if q.b=64 then s.regs 6=BitVec.ofNat 64 z.sum else s.regs 5=BitVec.ofNat 64 z.prev)

theorem savedT.pass (b : savedT q z t0 s n) (g : saved s t) : savedT q z t0 t n := by
  unfold savedT at b ⊢
  split at b <;> rename_i h
  · rw [ite_eq_left h];exact b.trans g
  · rw [ite_eq_right h,g.r3,g.r14];exact b

theorem backup.pass (h : Real q) (b : backup q z t0 m) (e : Space q z m)
    (f : MemFrame m m1 (side q z)) : backup q z t0 m1 := by
  have lo := e.lo
  have top := Buffer.floor.2.1
  refine ⟨(f.readLE _ _ ?_).trans b.1,fun sm => ⟨(f.readLE _ _ ?_).trans (b.2 sm).1,
    (f.readLE _ _ ?_).trans (b.2 sm).2.1,(f.readLE _ _ ?_).trans (b.2 sm).2.2⟩⟩
  all_goals rcases h with rfl|rfl
  all_goals try (exfalso;apply (show long.b≠64 by decide);assumption)
  all_goals simp [side,Kind.pre,Kind.d,short,long] <;> omega

theorem tally.pass (h : Real q) (b : tally q z m n) (e : Space q z m)
    (f : MemFrame m m1 (side q z)) : tally q z m1 n := by
  have lo := e.lo
  have top := Buffer.floor.2.1
  intro sm
  refine (f.readLE _ _ ?_).trans (b sm)
  rcases h with rfl|rfl <;> simp [side,Kind.d,short,long] <;> omega

theorem sideWide (h : Real q) (f : MemFrame m m1 (side q z)) :
    MemFrame m m1 (footprint q z) := by
  apply f.mono
  rcases h with rfl|rfl <;> simp [footprint,side,Kind.d,short,long] <;> intros <;> omega

theorem Space.place (e : Space q z m) (l : Shape q) : z.sp≤q.d z ∧ q.d z+24≤2^47 ∧ bssEnd≤q.d z := by
  have := e.lo
  have := e.hi
  have := l.vec
  unfold Kind.d;omega

theorem Space.desc (e : Space q z m) (l : Shape q) : m.accessible (q.d z) 24 true :=
  e.wr (by unfold Kind.d;omega) (by have := l.vec;unfold Kind.d;omega)

theorem Space.numbers (e : Space q z m) : z.prev<2^32 ∧ z.len<2^32 ∧ z.sum<2^32 ∧ z.sum≤z.len+z.prev := by
  have := e.max
  have := e.countOk
  unfold Job.sum;omega

theorem stableInput (q : Kind) (z : Job) (e : Space q z m) (l : Shape q) (h : 80≤q.u) :
    Outside z.a z.len (footprint q z) := by
  have := e.left
  have := e.sep
  have := l.vec
  simp [footprint,Kind.d];split <;> omega

end Sha.Tail
end HarnessX86.Process
