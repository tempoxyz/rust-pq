import HarnessX86.QPaint
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

open Digest

theorem lowByte (m : Memory) (a : Nat) : (m.readLE a 4)%256=m.readLE a 1 := by
  have e := Janus.Tactic.elem_readLE_8 m (a:=a) (by decide : 0+1≤4)
  simpa [Janus.Arm64.elem] using e

theorem one_byte (v : Nat) : leBytes (v%256) 1=Spec.toByte v 1 := by
  simp [leBytes,Spec.toByte,List.range_succ] <;> bv_omega

theorem single_byte (m : Memory) (a : Nat) :
    leBytes (m.readLE a 1) 1=Spec.toByte (m.readLE a 4) 1 := by rw [← lowByte,one_byte]

theorem paint_out (m : Memory) (sp v k j : Nat) (h : j<k) :
    outBytes (paint m sp v k) (sp+16+64*j) 64 =
      (outBytes m (sp+16+64*j) 64).take 9 ++ leBytes v 1 ++
      (outBytes m (sp+16+64*j) 64).drop 10 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [paint]
    by_cases eq : j=k
    · subst j
      have f := paint_frame m sp v k
      rw [out_join _ _ 10 54,out_join _ (sp+16+64*k) 9 1,
        show sp+(25+64*k)=sp+16+64*k+9 by omega,
        out_store,out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega),
        bytes_frame f _ _ (by simp),bytes_frame f _ _ (by simp <;> omega),
        ← out_take _ _ _ _ (by decide), ← out_drop _ _ _ _ (by decide)]
    · rw [out_stable _ _ _ _ _ _ (by omega),ih (by omega)]

theorem retag (a : Spec.Adrs) (v n : Nat) (msg : Bytes) :
    (cell a n msg).take 9 ++ Spec.toByte v 1 ++ (cell a n msg).drop 10 =
    cell {a with typ:=v} n msg := by
  have len9 : (Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8).length=9 := by simp [tlen]
  have len10 : (Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.typ 1).length=10 := by
    rw [List.length_append,len9,tlen]
  have t : (cell a n msg).take 9=Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 := by
    simp only [cell,compressed,Digest.head, List.append_assoc]
    rw [← List.append_assoc (Spec.toByte a.layer 1) (Spec.toByte a.tree 8),takeFrom len9]
  rw [t]
  simp only [cell,compressed,Digest.head,List.append_assoc]
  rw [← List.append_assoc (Spec.toByte a.layer 1) (Spec.toByte a.tree 8)
        (Spec.toByte a.typ 1 ++ _),
      ← List.append_assoc (Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8) (Spec.toByte a.typ 1),
      dropFrom len10]

end Sha.Keys
end HarnessX86.Process
