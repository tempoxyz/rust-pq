import HarnessX86.VConstants
import HarnessX86.DWords
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

/-- A read-only view of the linked part of .rodata containing the SHA constants. -/
structure Rom (m : Memory) : Prop where
  read : m.accessible 0x200260 (0x2034ec-0x200260) false
  eq : ∀ x n, 0x200260 ≤ x → x+n ≤ 0x2034ec → m.readLE x n = Verify.rom.readLE x n

theorem Rom.frame (c : Rom m) (f : MemFrame m m1 rs) (o : Outside 0x200260 (0x2034ec-0x200260) rs) :
    Rom m1 := by
  refine ⟨(f.accessible _ _ _).trans c.read,?_⟩
  intro x n lo hi
  rw [f.readLE _ _ (o.of_sub (by omega) (by omega)),c.eq _ _ lo hi]

theorem ofSet {b : Boot} {op set : BitVec 8} (h : AtSet b op set xs s) : Rom s.mem := by
  constructor
  · exact readAccess _ ⟨0x200000,0x34ec,false⟩ _ _ (by rw [h.regs];simp [regions])
      (by decide) (by decide) (by decide)
  intro x n l u
  apply le_eq
  intro i bi ei
  rw [h.const _ (by omega),mappedByte,ite_eq_right (by omega)]
  change (if i < 0x200000 then _ else if i < 0x200200 then _
    else if i < 0x2034ec then BitVec.ofNat 8 (roTail[i-0x200260]?.getD 0) else _) = _
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  rfl


def view (data : List Nat) : Memory := ⟨fun i => BitVec.ofNat 8 (data[i]?.getD 0),[]⟩

def readTable (data : List Nat) (k : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (view data).readLE 0 k :: readTable (data.drop k) k n

theorem view_drop (data : List Nat) (offset j n : Nat) :
    (view (data.drop offset)).readLE j n = (view data).readLE (offset+j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [readLE_succ,readLE_succ,ih,Nat.add_assoc];simp [view,List.getElem?_drop]

theorem readTable_get (data : List Nat) (k n i : Nat) (hi : i<n) :
    (readTable data k n)[i]! = (view data).readLE (k*i) k := by
  induction n generalizing i data with
  | zero => omega
  | succ n ih =>
    rw [readTable]
    cases i with
    | zero => simp
    | succ i =>
      change (readTable (data.drop k) k n)[i]! = _
      rw [ih _ _ (by omega),view_drop,Nat.mul_succ,Nat.add_comm]

theorem asTable {w : Nat} (ws : List (BitVec w)) (a k r : Nat)
    (table : readTable (roTail.drop (a-0x200260)) k r = ws.map BitVec.toNat)
    (nr : ws.length=r) (ha : 0x200260 ≤ a) (hi : i < r) :
    Verify.rom.readLE (a+k*i) k = ws[i]!.toNat := by
  have h := readTable_get (roTail.drop (a-0x200260)) k r i hi
  rw [table,getElem!_pos (ws.map BitVec.toNat) i (by simp;omega),List.getElem_map,view_drop] at h
  rw [getElem!_pos ws i (by omega),h]
  clear h table hi
  generalize k*i = j
  induction k generalizing j with
  | zero => simp only [readLE_zero]
  | succ k ih =>
    rw [readLE_succ,readLE_succ,Nat.add_assoc,Nat.add_assoc,ih]
    simp only [Verify.rom,view,show a+j-0x200260=a-0x200260+j by omega]

theorem table32 : readTable (roTail.drop (0x2007a0-0x200260)) 4 64 =
    Spec.SHA256.K.map BitVec.toNat := by decide +kernel

theorem Rom.k32 (c : Rom m) (hi : i < 64) :
    m.readLE (0x2007a0+4*i) 4 = Spec.SHA256.K[i]!.toNat := by
  rw [c.eq _ _ (by omega) (by omega)]
  exact asTable _ _ _ _ table32 rfl (by decide) hi


theorem table64 : readTable (roTail.drop (0x2008a0-0x200260)) 8 80 =
    Spec.SHA512.K.map BitVec.toNat := by decide +kernel

theorem Rom.k64 (c : Rom m) (hi : i < 80) :
    m.readLE (0x2008a0+8*i) 8 = Spec.SHA512.K[i]!.toNat := by
  rw [c.eq _ _ (by omega) (by omega)]
  exact asTable _ _ _ _ table64 rfl (by decide) hi

end Sha
end HarnessX86.Process
