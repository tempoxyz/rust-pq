import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentMath
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

/-- The end counters are real stack words and their tails are
untouched, even when the forest has fewer than 35 trees. -/
def cell (sp : BitVec 64) (d : Args) (j r i : Nat) : SepProp :=
  ((sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       ((sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i r)) ∗
       ((sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i r + 1))

def group (sp : BitVec 64) (d : Args) (j r i : Nat) : Nat → SepProp
  | 0 => emp
  | m+1 => cell sp d j r i ∗ group sp d j r (i+1) m

theorem snoc (sp : BitVec 64) (d : Args) (j r i m : Nat) :
    group sp d j r i (m+1) = group sp d j r i m ∗ cell sp d j r (i+m) := by
  induction m generalizing i with
  | zero => simp only [group,emp_sepConj,Nat.add_zero,sepConj_emp]
  | succ m ih =>
    rw [group,ih (i+1),show i+1+m = i+(m+1) by omega,← sepConj_assoc,← group]

def iv (d : Args) (r z m : Nat) := (List.range m).map (cnt d r z)

theorem lenIv (d : Args) (r z m : Nat) : (iv d r z m).length = m := by simp [iv]

theorem stepIv (d : Args) (r z m : Nat) :
    iv d r z (m+1) = iv d r z m ++ [cnt d r z m] := by simp [iv,List.range_succ]

theorem packed (sp : BitVec 64) (d : Args) (j r m : Nat) :
    group sp d j r 0 m =
      ((sp + 3064#64) ↦ₛ tier d j m) ∗ ((sp + 2784#64) ↦ₛ enc32 (iv d r 0 m)) ∗
      ((sp + 2924#64) ↦ₛ enc32 (iv d r 1 m)) := by
  induction m with
  | zero => simp [group,tier,iv,enc32,pointsToBytes_nil]
  | succ m ih =>
    have a : tier d j (m+1) = tier d j m ++ atNode d m j := by
      simp [tier,List.range_succ]
    rw [snoc,ih,a,stepIv,stepIv,enc32_append,enc32_append,pointsToBytes_append,
      pointsToBytes_append,pointsToBytes_append,enc32_length,enc32_length,
      lenIv,lenIv,tier_length,cell,pointsTo32_eq_pointsToBytes,pointsTo32_eq_pointsToBytes,Nat.zero_add]
    rw [show sp + BitVec.ofNat 64 (3064+16*m) = sp + 3064#64 + BitVec.ofNat 64 (16*m)
      by rw [BitVec.add_assoc,← BitVec.ofNat_add]]
    simp only [cnt,Nat.add_zero,enc32,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    ac_rfl

def zeroTail (sp : BitVec 64) (d : Args) : SepProp :=
  ((sp + 2784#64 + BitVec.ofNat 64 (4*d.k)) ↦ₛ enc32 (List.replicate (35-d.k) 0#32)) ∗
  ((sp + 2924#64 + BitVec.ofNat 64 (4*d.k)) ↦ₛ enc32 (List.replicate (35-d.k) 0#32))

theorem matrix (s : State) (d : Args) (j r : Nat) :
    ((s.sp + 3064#64) ↦ₛ tier d j d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d r 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d r 1)) =
      group s.sp d j r 0 d.k ∗ zeroTail s.sp d := by
  have a : ∀ z, lanes d r z = iv d r z d.k ++ List.replicate (35-d.k) 0#32 := fun _ => rfl
  rw [a,a,enc32_append,enc32_append,pointsToBytes_append,pointsToBytes_append,
    enc32_length,enc32_length,lenIv,lenIv,packed,zeroTail];ac_rfl

end Path

end Harness.Sha2.Fpk16
