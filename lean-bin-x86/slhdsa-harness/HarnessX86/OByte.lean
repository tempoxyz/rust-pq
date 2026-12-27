import HarnessX86.OEnsure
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

def again (q : Kind) (pad : Bool) := if pad then q.ztest else q.loop
def next (q : Kind) (pad : Bool) (n : Nat) := if n%q.b=q.gap then q.tail else again q pad

def store (q : Kind) (z : Job) (m : Memory) (ptr n : Nat) (pad : Bool) :=
  (m.writeLE (ptr+n) 1 (if pad then 0 else 128)).writeLE (q.d z+16) 8 (n+1)

def written (q : Kind) (z : Job) (t0 s : State) (cap n : Nat) (pad : Bool) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs q.ti=BitVec.ofNat 64 n ∧ marked q z t0 s ∧
  (pad=true → extraRegs q z s true ∧ s.regs 0=BitVec.ofNat 64 cap)

def Byte (q : Kind) (pad : Bool) :=
  ∀ (s t0 : State) (z : Job) (ptr cap n : Nat),
    s.rip=BitVec.ofNat 64 (afterPC q pad) → Have q z t0 s ptr cap n pad →
    s.mem.readLE (q.d z+8) 8=ptr → backup q z t0 s.mem → tally q z s.mem (subtotal z pad) →
    n<256 → z.len+z.prev<2^32 → z.used≤z.len → z.sp+q.u≤2^47 →
    s.mem.accessible z.sp q.u true → ptr+n+1≤z.sp → s.mem.accessible (ptr+n) 1 true →
    ReachesRet image (BitVec.ofNat 64 (next q pad (n+1))) s fun t =>
      written q z t0 t cap (n+1) pad ∧ t.mem=store q z s.mem ptr n pad

theorem mask6 (n : Nat) : n &&& 63=n%64 := Nat.and_two_pow_sub_one_eq_mod n 6
theorem mask7 (n : Nat) : n &&& 127=n%128 := Nat.and_two_pow_sub_one_eq_mod n 7

theorem lowTest6 (x : BitVec 32) : (x &&& 63#32 = 56#32) ↔ x.toNat%64=56 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and];exact congrArg (· = 56) (mask6 x.toNat) |>.to_iff

theorem lowTest7 (x : BitVec 32) : (x &&& 127#32 = 112#32) ↔ x.toNat%128=112 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and];exact congrArg (· = 112) (mask7 x.toNat) |>.to_iff

end Sha.Tail
end HarnessX86.Process
