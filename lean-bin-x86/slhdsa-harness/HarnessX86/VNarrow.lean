import HarnessX86.VCompare
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

theorem sameWord (m : Memory) (a b n : Nat) (e : outBytes m a n = outBytes m b n) :
    m.readLE a n = m.readLE b n := by
  induction n with
  | zero => rw [readLE_zero,readLE_zero]
  | succ n ih =>
    rw [outBytes_succ,outBytes_succ] at e
    obtain ⟨f,g⟩ := List.append_inj e (by simp [out_len])
    simp only [List.cons.injEq,and_true] at g
    rw [readLE_add,readLE_add m b n 1,ih f,readLE_one,readLE_one,g]

theorem eqWord (m : Memory) (a b : Nat) :
    BitVec.ofNat 64 (m.readLE a 8) = BitVec.ofNat 64 (m.readLE b 8) ↔
    outBytes m b 8 = outBytes m a 8 := by
  constructor
  · intro e
    have f := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readLE_lt m a 8),
      Nat.mod_eq_of_lt (readLE_lt m b 8)] at f
    rw [← out_read,← out_read m a,f]
  · intro h
    rw [sameWord _ _ _ _ h]

theorem eqPair (m : Memory) (a b : Nat) :
    outBytes m a 16 = outBytes m b 16 ↔
    outBytes m (a+8) 8 = outBytes m (b+8) 8 ∧ outBytes m a 8 = outBytes m b 8 := by
  rw [out_join m a 8 8,out_join m b 8 8]
  exact ⟨fun h => (List.append_inj h (by simp [out_len])).symm,fun h => by rw [h.1,h.2]⟩

theorem orZeros (x y : BitVec 64) : (x ||| y).toNat = 0 ↔ x = 0#64 ∧ y = 0#64 := by
  rw [← BitVec.or_eq_zero_iff]
  exact ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by rw [h];rfl⟩

theorem test16 : Test v16 := by
  intro s sp pc h4 top wr
  simp only [V.frame,Nat.reduceAdd] at top wr
  janus64_run
  simp only [answer,setRegF,reduceCtorEq,ite_true,ite_false,setAL,orZeros,
    BitVec.xor_eq_zero_iff,eqWord,eqRoot,beq_iff_eq,root,eqPair,Nat.add_assoc,Nat.reduceAdd]

end Verify
end HarnessX86.Process
