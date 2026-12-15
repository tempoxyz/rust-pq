import HarnessX86.LNode
import HarnessX86.LPending
import HarnessX86.YPair
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}
variable {j0 idx h : Nat}

def putNode (n : Nat) (m : Memory) (a : Nat) (s : State) :=
  let m := m.writeLE a 8 (s.regs 1).toNat
  let m := m.writeLE (a+8) 8 (s.regs 0).toNat
  let m := m.writeLE (a+16) 8 (s.regs 2).toNat
  if n=24 then m else m.writeLE (a+24) 8 (s.regs 6).toNat

def putSibling (n : Nat) (m src : Memory) (a b : Nat) :=
  let m := m.writeLE (a+16) (n-16) (src.readLE (b+16) (n-16))
  m.writeLE a 16 (src.readLE b 16)

def putBoth (n : Nat) (s : State) (m : Memory) (a b idx : Nat) :=
  if idx%2=0 then putSibling n (putNode n m a s) s.mem (a+n) b
  else putNode n (putSibling n m s.mem a b) (a+n) s

theorem putNode_out (w : r.n=24 ∨ r.n=32) (m : Memory) (a sp : Nat) (s : State) :
    MemFrame m (putNode r.n m a s) [(a,a+r.n)] ∧
    outBytes (putNode r.n m a s) a r.n=node r sp s := by
  rcases w with h|h <;> simp only [h,putNode,node,Nat.reduceEqDiff,ite_true,ite_false]
  · constructor
    · iterate 3 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
      exact MemFrame.refl _ _
    rw [out_join _ a 16 8,out_join _ a 8 8]
    simp (disch:=omega) only [out_stable,out_store]
  · constructor
    · iterate 4 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
      exact MemFrame.refl _ _
    rw [out_join _ a 24 8,out_join _ a 16 8,out_join _ a 8 8]
    simp (disch:=omega) only [out_stable,out_store]

theorem putSibling_out (w : 16≤n) (m src : Memory) (a b : Nat) :
    MemFrame m (putSibling n m src a b) [(a,a+n)] ∧
    outBytes (putSibling n m src a b) a n=outBytes src b n := by
  unfold putSibling
  constructor
  · iterate 2 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  have splitAt16 : ∀ (t : Memory) (p : Nat),outBytes t p n=outBytes t p 16++outBytes t (p+16) (n-16) := by
    intro t p
    have fj := out_join t p 16 (n-16)
    rwa [show 16+(n-16)=n by omega] at fj
  rw [splitAt16,splitAt16 src,out_store,out_stable _ _ _ _ _ _ (by omega),out_store,out_read,out_read]

theorem putBoth_out (w : r.n=24 ∨ r.n=32) (s : State) (m : Memory) (a b sp idx : Nat) :
    MemFrame m (putBoth r.n s m a b idx) [(a,a+r.n+r.n)] ∧
    outBytes (putBoth r.n s m a b idx) a (r.n+r.n)=pair idx (node r sp s) (outBytes s.mem b r.n) := by
  have mn : 16≤r.n := by omega
  unfold putBoth pair
  split
  · obtain ⟨f,l⟩ := putNode_out w m a sp s
    obtain ⟨g,d⟩ := putSibling_out mn (putNode r.n m a s) s.mem (a+r.n) b
    exact ⟨f.trans g (by simp;intros;omega),by rw [out_join,bytes_frame g _ _ (by simp),l,d]⟩
  · obtain ⟨f,l⟩ := putSibling_out mn m s.mem a b
    obtain ⟨g,d⟩ := putNode_out w (putSibling r.n m s.mem a b) (a+r.n) sp s
    exact ⟨f.trans g (by simp;intros;omega),by rw [out_join,bytes_frame g _ _ (by simp),l,d]⟩

end Sha.Recover
end HarnessX86.Process
