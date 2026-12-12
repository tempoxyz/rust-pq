import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

/-- A node carried in the three or four general-purpose registers selected by this build. -/
def asBytes (w0 w1 w2 w3 : BitVec 64) : List (BitVec 8) := unpack64 w0 ++ unpack64 w1 ++ unpack64 w2 ++ unpack64 w3

theorem asBytes_length (w0 w1 w2 w3 : BitVec 64) : (asBytes w0 w1 w2 w3).length = 32 := by
  simp [asBytes]

theorem words_le (p w0 w1 w2 w3 : BitVec 64) :
    (p ↦ₛ (asBytes w0 w1 w2 w3)) =
      ((p ↦₆₄ w0) ∗
       ((p + 8#64) ↦₆₄ w1) ∗
       ((p + 16#64) ↦₆₄ w2) ∗
       ((p + 24#64) ↦₆₄ w3)) := by
  simp only [asBytes,pointsToBytes_append, ← pointsTo64_eq_pointsToBytes, List.length_append,
    unpack64_length, sepConj_assoc,Nat.reduceAdd]

theorem reversed (t : BitVec 64) :
    unpack64 (rev64 t) =
    [t.extractLsb' 56 8, t.extractLsb' 48 8, t.extractLsb' 40 8, t.extractLsb' 32 8, t.extractLsb' 24 8, t.extractLsb' 16 8, t.extractLsb' 8 8, t.extractLsb' 0 8] := by
  unfold unpack64
  simp only [List.cons.injEq,and_true]
  exact ⟨by unfold rev64; bv_slice, by unfold rev64; bv_slice, by unfold rev64; bv_slice, by unfold rev64; bv_slice, by unfold rev64; bv_slice, by unfold rev64; bv_slice, by unfold rev64; bv_slice, by unfold rev64; bv_slice⟩

theorem digest (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64) :
    truncH [t0, t1, t2, t3, t4, t5, t6, t7] = (asBytes (rev64 t0) (rev64 t1) (rev64 t2) (rev64 t3)) := by
  simp only [truncH,SF.digest8,asBytes,reversed]
  rfl

def Output (s : State) (w0 w1 w2 w3 : BitVec 64) : Prop :=
  s.readReg64 (.gpr 15#5) = w0 ∧
     s.readReg64 (.gpr 14#5) = w1 ∧
     s.readReg64 (.gpr 13#5) = w2 ∧
     s.readReg64 (.gpr 12#5) = w3

def Result (s : State) (bs : List (BitVec 8)) : Prop :=
  ∃ w0 w1 w2 w3 : BitVec 64, bs = (asBytes w0 w1 w2 w3) ∧ Output s w0 w1 w2 w3

def Header (s : State) (q : BitVec 64) (ti j r extra : Nat) (w0 w1 w2 w3 : BitVec 64) : Prop :=
  s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (ti) ∧
     s.readReg64 (.gpr 12#5) = w3 ∧
     s.readReg64 (.gpr 13#5) = w2 ∧
     s.readReg64 (.gpr 14#5) = w1 ∧
     s.readReg64 (.gpr 15#5) = w0 ∧
     s.readReg64 (.gpr 21#5) = q ∧
     s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (extra) ∧
     s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (r) ∧
     s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j+1)

def Cursor (s : State) (q : BitVec 64) (j r extra : Nat) : Prop :=
  s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (extra) ∧
     s.readReg64 (.gpr 21#5) = q ∧
     s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (r) ∧
     s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j+1)

def Carry (s : State) (q : BitVec 64) (j r extra : Nat) (h i : BitVec 32) (_w0 : BitVec 64) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (be32 i) ∧
     s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (be32 h) ∧
     s.readReg64 (.gpr 21#5) = q ∧
     s.readReg64 (.gpr 22#5) = (BitVec.setWidth 64 (be32 i) >>> 8) ∧
     s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (extra) ∧
     s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (r) ∧
     s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j+1) ∧
     s.readReg64 (.gpr 26#5) = (BitVec.setWidth 64 (be32 h) >>> 16) ∧
     s.readReg64 (.gpr 27#5) = (BitVec.setWidth 64 (be32 h) >>> 8) ∧
     s.readReg64 (.gpr 28#5) = (BitVec.setWidth 64 (be32 h) >>> 24) ∧
     s.readReg64 (.gpr 29#5) = (BitVec.setWidth 64 (be32 i) >>> 16)

theorem carry_cursor {s : State} {q : BitVec 64} {j r extra : Nat} {h i : BitVec 32} {w0 : BitVec 64}
    (c : Carry s q j r extra h i w0) : Cursor s q j r extra := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := c
  exact ⟨x23, x21, x24, x25⟩

theorem keep_carry {s t : State} {q : BitVec 64} {j r extra : Nat} {h i : BitVec 32} {w0 : BitVec 64}
    (c : Carry s q j r extra h i w0) (cs : CalleeSavedPreserved s t) : Carry t q j r extra h i w0 := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := c
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, _⟩ := cs
  exact ⟨c19.trans x19, c20.trans x20, c21.trans x21, c22.trans x22, c23.trans x23, c24.trans x24, c25.trans x25, c26.trans x26, c27.trans x27, c28.trans x28, c29.trans x29⟩

theorem keep_cursor {s t : State} {q : BitVec 64} {j r extra : Nat}
    (c : Cursor s q j r extra) (cs : CalleeSavedPreserved s t) : Cursor t q j r extra := by
  obtain ⟨x23, x21, x24, x25⟩ := c
  obtain ⟨_, _, c21, _, c23, c24, c25, _, _, _, _, _⟩ := cs
  exact ⟨c23.trans x23, c21.trans x21, c24.trans x24, c25.trans x25⟩

end Harness.Sha2.Xpk32
