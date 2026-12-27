import HarnessX86.Arena
import HarnessX86.Clone
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {m u : Memory} {rs : List (Nat × Nat)} {off cap old ptr sp d ret : Nat} {k : Kind}

theorem Kind.places (k : Kind) (off : Nat) :
    base+off ≤ k.fresh off ∧ k.fresh off ≤ base+off+3 := by
  cases k <;> simp [Kind.fresh,base] <;> omega

theorem Kind.endpoint (k : Kind) (off n : Nat) :
    k.fresh off + k.bytes n = base + k.endOff off n := by
  have := k.places off
  unfold endOff; omega

theorem Kind.nonneg (k : Kind) (n : Nat) : n ≤ k.bytes n ∧ k.bytes n ≤ 4*n := by
  cases k <;> simp [Kind.bytes] <;> omega

theorem Kind.incr (k : Kind) (h : old ≤ cap) : k.bytes old ≤ k.bytes cap := by
  cases k <;> simp [Kind.bytes] <;> omega

theorem Kind.depth (k : Kind) : k.pushed.length = 5 := by cases k <;> rfl
theorem Kind.live (k : Kind) : k.after < 2^47 := by cases k <;> decide
theorem Kind.zero (k : Kind) : k.bytes 0 = 0 := by cases k <;> rfl

theorem Kind.stays {s t : State} (k : Kind) (h : saved s t) : t.regs k.restored = s.regs k.restored := by
  cases k
  · exact h.r13
  · exact h.r5
  · exact h.r5

/-- The bump-pointer invariant, including the writable counter just after the pool. -/
structure Pool (m : Memory) (off : Nat) : Prop where
  free : off ≤ limit
  endAt : m.readLE cursor 8 = off
  area : m.accessible base (limit+8) true
  got : HasCopy m

theorem Pool.wr (e : Pool m off) {a n : Nat} (lo : base ≤ a) (hi : a+n ≤ cursor+8) :
    m.accessible a n true :=
  accessible_mono _ e.area lo (by unfold cursor at hi;unfold base limit;omega)

theorem Pool.rd (e : Pool m off) {a n : Nat} (lo : base ≤ a) (hi : a+n ≤ cursor+8) :
    m.accessible a n false := accessible_read_of_write _ (e.wr lo hi)

theorem Pool.cnt (e : Pool m off) : m.accessible cursor 8 true := e.wr (by decide) (by omega)

theorem Pool.pass (e : Pool m off) (f : MemFrame m u rs)
    (ro : Outside 0x227da0 8 rs) (co : Outside cursor 8 rs) : Pool u off :=
  ⟨e.free,(f.readLE _ _ co).trans e.endAt,(f.accessible _ _ _).trans e.area,e.got.frame f ro⟩

theorem Pool.advance (e : Pool m off) {next : Nat} (f : MemFrame m u rs)
    (ro : Outside 0x227da0 8 rs) (free : next ≤ limit) (h : u.readLE cursor 8 = next) : Pool u next :=
  ⟨free,h,(f.accessible _ _ _).trans e.area,e.got.frame f ro⟩

structure Space (k : Kind) (sp d ptr old cap off : Nat) (m : Memory) : Prop where
  pool : Pool m off
  lo : bssEnd+8 ≤ sp
  hi : sp+48 ≤ 2^47
  stack : m.accessible (sp-8) 56 true
  below : sp+48 ≤ d
  top : d+24 ≤ 2^47
  writable : m.accessible d 24 true
  pos : 0 < cap
  grows : old ≤ cap
  fits : k.endOff off cap ≤ limit
  prior : 0 < old → base ≤ ptr ∧ ptr + k.bytes old ≤ base+off

theorem Space.bounds (e : Space k sp d ptr old cap off m) :
    cap ≤ limit ∧ k.bytes cap ≤ limit ∧ k.fresh off+k.bytes old ≤ cursor ∧
    k.fresh off+k.bytes cap ≤ cursor := by
  have f := e.fits
  have c := k.endpoint off cap
  have le := k.incr e.grows
  have l := (k.nonneg cap).1
  have p := (k.places off).1
  have : cursor = base+limit := rfl
  omega

theorem Space.pass (e : Space k sp d ptr old cap off m) (f : MemFrame m u rs)
    (ro : Outside 0x227da0 8 rs) (co : Outside cursor 8 rs) : Space k sp d ptr old cap off u :=
  ⟨e.pool.pass f ro co,e.lo,e.hi,(f.accessible _ _ _).trans e.stack,e.below,e.top,
    (f.accessible _ _ _).trans e.writable,e.pos,e.grows,e.fits,e.prior⟩

theorem out_copy (m : Memory) (d a n : Nat) :
    outBytes (copyMem m d a n) d n = outBytes m a n := by
  rw [← out_read,show (copyMem m d a n).readLE d n = m.readLE a n from copy_read _ _ _ _ 0 _ (by omega),
    out_read]

end Arena
end HarnessX86.Process
