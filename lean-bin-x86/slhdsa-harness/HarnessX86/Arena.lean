import HarnessX86.Memcpy
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena

abbrev base : Nat := 0x228db0
abbrev limit : Nat := 0x1000000
abbrev cursor : Nat := 0x1228db0

/-- The specialized byte allocator and the two actual layouts passed
to the common allocation routine. Sizes and capacities are in elements. -/
inductive Kind where
  | fast | byte | word
  deriving DecidableEq

namespace Kind
abbrev bytes (k : Kind) (n : Nat) := match k with
  | .word => 4*n
  | _ => n
abbrev fresh (k : Kind) (off : Nat) := match k with
  | .word => 4*((base+off+3)/4)
  | _ => base+off
abbrev endOff (k : Kind) (off cap : Nat) := k.fresh off - base + k.bytes cap
abbrev entry : Kind → Nat
  | .fast => 0x205aa0
  | _ => 0x20c370
abbrev pick : Kind → Nat
  | .fast => 0x205abb
  | _ => 0x20c3ae
abbrev after : Kind → Nat
  | .fast => 0x205b00
  | _ => 0x20c416
abbrev emit : Kind → Nat
  | .fast => 0x205b0b
  | _ => 0x20c47b
abbrev restored : Kind → Nat
  | .fast => 13
  | _ => 5
abbrev pushed : Kind → List Nat
  | .fast => [3,12,14,15,5]
  | _ => [3,12,13,14,15]
abbrev src : Kind → Nat
  | .fast => 2
  | _ => 10
abbrev sizeReg : Kind → Nat
  | .fast => 1
  | _ => 0
def Layout (k : Kind) (s : State) : Prop := match k with
  | .fast => True
  | .byte => s.regs 8 = 1 ∧ s.regs 9 = 1
  | .word => s.regs 8 = 4 ∧ s.regs 9 = 4
def Meta (k : Kind) (s : State) : Prop := match k with
  | .fast => s.regs 0 = 0x1000000
  | .byte => s.regs 8 = 1 ∧ s.regs 9 = 1
  | .word => s.regs 8 = 4 ∧ s.regs 9 = 4
end Kind

def Head (k : Kind) : Prop :=
  ∀ (s : State) (sp cap : Nat), s.rip = BitVec.ofNat 64 k.entry →
    s.regs 4 = BitVec.ofNat 64 (sp+40) → s.regs 1 = BitVec.ofNat 64 cap → k.Layout s →
    sp+48 ≤ 2^47 → cap ≤ limit → s.mem.accessible sp 40 true →
    ReachesRet image (BitVec.ofNat 64 k.pick) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 7 = s.regs 7 ∧ t.regs 6 = s.regs 6 ∧
      t.regs k.src = s.regs 2 ∧ t.regs k.sizeReg = BitVec.ofNat 64 (k.bytes cap) ∧
      t.regs k.restored = s.regs k.restored ∧ k.Meta t ∧ t.mem = spill s sp k.pushed

theorem fastHead : Head .fast := by
  intro s sp cap pc h4 h1 _ hs hc hw
  simp [Kind.entry,Kind.pick,Kind.src,Kind.sizeReg,Kind.bytes,Kind.restored,Kind.pushed,
    Kind.Meta,limit] at pc hc ⊢
  janus64_run until [0x205abb,0x205b19]
  all_goals first | (simp [spill]; bv_omega) | (simp_all [BitVec.msb_eq_decide] <;> omega)

theorem byteHead : Head .byte := by
  rintro s sp cap pc h4 h1 ⟨h8,h9⟩ hs hc hw
  simp [Kind.entry,Kind.pick,Kind.src,Kind.sizeReg,Kind.bytes,Kind.restored,Kind.pushed,
    Kind.Meta,limit] at pc hc ⊢
  janus64_run until [0x20c3ae,0x20c3a2]
  · simp [spill];bv_omega
  · exfalso
    apply hbr
    rw [ite_eq_right (by omega : ¬(¬cap < 9223372036854775807 ∧ ¬9223372036854775809+cap=0)),
      ite_eq_left (by omega : cap / 18446744073709551616 = 0)]
    rfl

theorem wordHead : Head .word := by
  rintro s sp cap pc h4 h1 ⟨h8,h9⟩ hs hc hw
  simp [Kind.entry,Kind.pick,Kind.src,Kind.sizeReg,Kind.bytes,Kind.restored,Kind.pushed,
    Kind.Meta,limit] at pc hc ⊢
  janus64_run until [0x20c3ae,0x20c3a2]
  · simp [spill];bv_omega
  · exfalso
    apply hbr
    rw [ite_eq_right (by omega : ¬(¬4*cap < 9223372036854775804 ∧ ¬9223372036854775812+4*cap=0)),
      ite_eq_left (by omega : 4*cap / 18446744073709551616 = 0)]
    rfl

end Arena
end HarnessX86.Process
