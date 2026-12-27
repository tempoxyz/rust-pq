import HarnessX86.DCall
import HarnessX86.ESwaps
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

def block (pk : Bytes) (r n : Nat) := pk ++ List.replicate (r-n) 0#8
def short (pk : Bytes) (n : Nat) := Spec.SHA256.compress Spec.SHA256.H0 (block pk 64 n)
def long (pk : Bytes) (n : Nat) := Spec.SHA512.compress Spec.SHA512.H0 (block pk 128 n)

theorem short_len (pk : Bytes) (n : Nat) : (short pk n).length=8 := W32.compress_size _ _
theorem long_len (pk : Bytes) (n : Nat) : (long pk n).length=8 := W64.compress_size _ _

def smallAt (n : Nat) := if n=32 then 96 else 64
def seedAt (n : Nat) := if n=32 then 64 else 96

/-- Rust lays out the 32-byte fields in a different order for category 5. -/
structure Cached (m : Memory) (d n : Nat) (pk : Bytes) : Prop where
  len : pk.length=n
  first : Bank m (d+smallAt n) (short pk n)
  second : n≠16 → Bank m d (long pk n)
  seed : outBytes m (d+seedAt n) n=pk

theorem Cached.pass (h : Cached m d n pk)
    (f : MemFrame m m1 rs) (o : Outside d (96+n) rs) : Cached m1 d n pk := by
  refine ⟨h.len,h.first.pass f (o.of_sub (by omega) ?_),fun e => (h.second e).pass f (o.of_sub (Nat.le_refl _) ?_),
    (bytes_frame f _ _ (o.of_sub (by omega) ?_)).trans h.seed⟩
  · rw [short_len]; unfold smallAt;split <;> omega
  · rw [long_len];omega
  · unfold seedAt;split <;> omega

theorem iv512 : readTable (roTail.drop (0x200348-0x200260)) 8 8 =
    Spec.SHA512.H0.map BitVec.toNat := by decide +kernel

theorem ivBank (c : Rom m) : Bank m 0x200348 Spec.SHA512.H0 := by
  intro i hi
  have h : i<8 := hi
  rw [c.eq _ _ (by omega) (by omega)]
  exact asTable _ _ _ _ iv512 rfl (by decide) h

theorem ivAccess (c : Rom m) : m.accessible 0x200348 64 false :=
  accessible_mono _ c.read (by decide) (by decide)

end Sha.Seed
end HarnessX86.Process
