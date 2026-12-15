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

/-- The two wide verifiers spill PK.root backwards, one byte at a time.
The comparison later visits these spills in the opposite order. -/
def reverseCopy (m q : Memory) (a d : Nat) : Nat → Memory
  | 0 => q
  | n+1 => reverseCopy m (q.writeLE (d+n) 1 (m.readLE a 1)) (a+1) d n

theorem reverseFrame (m q : Memory) (a d n : Nat) :
    MemFrame q (reverseCopy m q a d n) [(d,d+n)] := by
  induction n generalizing q a with
  | zero => exact MemFrame.refl _ _
  | succ n ih =>
    rw [reverseCopy]
    exact (memFrame_writeLE' _ _ _ _).trans (ih _ _) (by simp;intros;omega)

theorem reversed (m q : Memory) (a d n : Nat) :
    outBytes (reverseCopy m q a d n) d n = (outBytes m a n).reverse := by
  induction n generalizing a q with
  | zero => simp [outBytes]
  | succ n ih =>
    rw [reverseCopy,out_join _ d n 1,ih,bytes_frame (reverseFrame _ _ _ _ n) (d+n) 1 (by simp),
      out_store,out_read,show n+1=1+n by omega,out_join m a 1 n,List.reverse_append]
    simp [outBytes]

def rootCopy (v : V) (m : Memory) (sp : Nat) :=
  if v.n=16 then copyMem m (sp+v.root) (seed+v.n) v.n
  else reverseCopy m m (seed+v.n) (sp+v.root) v.n

theorem rootStored (v : V) (m : Memory) (sp : Nat) :
    MemFrame m (rootCopy v m sp) [(sp+v.root,sp+v.root+v.n)] ∧
    root v (rootCopy v m sp) sp = outBytes m (seed+v.n) v.n := by
  unfold rootCopy root
  split
  · exact ⟨copy_frame ..,copy_out ..⟩
  · exact ⟨reverseFrame ..,by simp [reversed]⟩

theorem twice (m : Memory) (a d : Nat) :
    (m.writeLE (d+8) 8 (m.readLE (a+8) 8)).writeLE d 8 (m.readLE a 8) = copyMem m d a 16 :=
  by
    refine as_copy ?_ ?_ rfl
    · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
      exact MemFrame.refl _ _
    · rw [out_join _ d 8 8,out_join m a 8 8,out_store,
        out_stable _ _ _ _ _ _ (by omega),out_store,out_read,out_read]

end Verify
end HarnessX86.Process
