import HarnessX86.YSmall
import HarnessX86.YCompressed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

theorem merges (g : known c) : Merge c := by
  rcases g with rfl|rfl|rfl
  · exact merge16
  · exact big24.merge
  · exact big32.merge

/-- Algorithm 9. Every leaf invokes the verified WOTS+ generator.
The sibling order is fixed by the two output addresses. -/
theorem xmss_node_with (g : known c) (hp : Keys.Params p c.w.q) (h : Nat) :
    Correct c p h := by
  induction h with
  | zero =>
    apply wrap g
    intro s z i pk e b pc r f _ _
    exact base g hp e b pc r f
  | succ h ih =>
    apply wrap g
    intro s z i pk e b pc r f hh arg
    have lo := e.lo
    have ct := e.pkLo
    have ff : c.frame=c.localSz+56 := rfl
    refine chain (children g ih e b pc r f hh arg) ?_
    rintro t tp ⟨t4,tmp,ft,info,a,left,right⟩
    have et := e.pass ft (by simp [work];omega)
    refine (merges g t p z pk i h hp et (b.pass ft (by simp [work];omega)) tp t4 tmp info a
      f.lt hh).mono ?_
    rintro u ⟨u4,fu,out⟩
    refine ⟨u4,ft.trans fu (by simp [work,result] <;> intros <;> omega),?_⟩
    rw [out,pair,left,right]
    unfold outcome
    rw [Spec.xmssNode]
    rfl

end Sha.Tree
end HarnessX86.Process
