/- Multi-block SHAKE absorption with the source outside the mutable sponge.
The message-length comparison is register-based; fixed-width endpoint loops
compare against a literal. A full rate block invokes the linked permutation. -/
import HarnessX86.RateProof
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Stream
variable {l : ByteLoop} {s t u : State} {a sp i pos ret buf : Nat} {dyn : Bool}

abbrev live := [3,4,5,12,13,14,15]

def Keep (idx : Nat) (s t : State) := ∀ r ∈ live, r ≠ idx → t.regs r = s.regs r

theorem Keep.trans (h : Keep i s t) (k : Keep i t u) : Keep i s u :=
  fun r a b => (k r a b).trans (h r a b)

theorem keepOfHeld (h : held i s t) : Keep i s t := by
  intro r hr ne
  exact h r (by simp [live] at hr;omega) ne

theorem keepOfSaved (h : saved s t) (h4 : t.regs 4 = s.regs 4) : Keep i s t := by
  intro r hr _
  simp [live] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.r3
  · exact h4
  · exact h.r5
  · exact h.r12
  · exact h.r13
  · exact h.r14
  · exact h.r15

def Bound (dyn : Bool) (s : State) (len : Nat) : Prop :=
  dyn = true → s.regs 3 = BitVec.ofNat 64 len

def Step (l : ByteLoop) (dyn : Bool) : Prop :=
  ∀ (s : State) (i : Nat), s.rip = BitVec.ofNat 64 l.latch →
    s.regs l.idx = BitVec.ofNat 64 i → i < l.len → l.len < 2^47 → Bound dyn s l.len →
    ReachesRet image (BitVec.ofNat 64 (if i+1 = l.len then l.done else l.head)) s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs l.idx = BitVec.ofNat 64 (i+1) ∧
      held l.idx s t ∧ t.mem = s.mem

theorem fixed (h : Latch l) : Step l false :=
  fun s i p r n _ _ => h s i p r n

def Full (l : ByteLoop) (buf ret : Nat) : Prop :=
  ∀ (s : State) (sp a i : Nat), s.rip = BitVec.ofNat 64 l.head →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs l.src = BitVec.ofNat 64 a →
    s.regs l.idx = BitVec.ofNat 64 i → s.regs 0 = 135 → s.regs buf = BitVec.ofNat 64 (sp+l.dst) →
    i < l.len → 248 ≤ sp → sp+l.dst+208 ≤ 2^47 → a+l.disp+l.len ≤ 2^47 →
    s.mem.accessible (sp-248) (248+l.dst+208) true → s.mem.accessible (a+l.disp) l.len false →
    s.mem.readLE (sp+l.dst+200) 8 = 135 →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+l.dst) ∧
      saved s t ∧
      t.mem = (feedAt s.mem (sp+l.dst) 135 (s.mem.bytes (a+l.disp+i))).writeLE (sp-8) 8 ret

def Reset (l : ByteLoop) (ret : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 ret → s.regs 4 = BitVec.ofNat 64 sp →
    sp+l.dst+208 ≤ 2^47 → s.mem.accessible (sp+l.dst+200) 8 true →
    ReachesRet image (BitVec.ofNat 64 l.latch) s fun t =>
      t.regs 0 = 0 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧
      t.mem = s.mem.writeLE (sp+l.dst+200) 8 0

structure Code (l : ByteLoop) (buf ret : Nat) (dyn : Bool) : Prop where
  index : l.idx ∈ [3,5,12,13,14,15]
  src : l.src ∈ live ∧ l.src ≠ l.idx
  aux : buf ∈ live ∧ buf ≠ l.idx
  count : dyn = true → 3 ≠ l.idx
  safe : (ret < 0x21a3c0 ∨ 0x21a3c0+1382 ≤ ret) ∧ ret < 2^47
  body : Body l
  step : Step l dyn
  last : Full l buf ret
  reset : Reset l ret

theorem Code.idx (c : Code l buf ret dyn) (h : saved s t) : t.regs l.idx = s.regs l.idx := by
  have i := c.index
  simp at i
  rcases i with e|e|e|e|e|e <;> rw [e]
  · exact h.r3
  · exact h.r5
  · exact h.r12
  · exact h.r13
  · exact h.r14
  · exact h.r15

theorem Code.pass (c : Code l buf ret dyn) (h : Keep l.idx s t) (b : Bound dyn s l.len) :
    Bound dyn t l.len := fun e => (h 3 (by decide) (c.count e)).trans (b e)

end Stream
end HarnessX86.Process
