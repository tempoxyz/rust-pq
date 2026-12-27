import HarnessX86.VFront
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

def early (v : V) (sp : Nat) := [(sp-8,sp+v.frame-8)]

abbrev stored (v : V) (sp : Nat) (s : State) (m : Memory) :=
  slots s m (sp+v.save) Forest.pushes

theorem stored.pass (z : stored v sp s m) (f : MemFrame m m1 (internal v sp))
    (lo : bssEnd+2048 ≤ sp) : stored v sp s m1 := by
  have : cursor+8 ≤ bssEnd := by decide
  exact slots.frame z f (by simp [internal,Forest.pushes];omega)

theorem recordFacts (pr : Profile v p) (g : Layout v) (b : FrontShape v)
    (lo : bssEnd+2048 ≤ sp) (e : t.mem =
      record v (spill s (sp+v.save) Forest.pushes) sp p.hp p.k p.d p.sigBytes) :
    MemFrame s.mem t.mem (early v sp) ∧ stored v sp s t.mem ∧
    ParamsOnStack v t sp p.hp p.k p.d p.sigBytes ∧ t.mem.readLE (sp-8) 8 = v.ct := by
  have order := b.order
  have ret := g.after.2.2.1
  have hp := pr.valid.hp_le
  have k := pr.valid.k_le
  have d := pr.valid.d_le
  have len := pr.bound
  have fr : v.frame=v.save+56 := rfl
  let q := spill s (sp+v.save) Forest.pushes
  have f : MemFrame q t.mem (below v sp) := by
    rw [e]
    unfold record
    iterate 5 apply memFrame_write_in _ _ _ _ (by simp [below] <;> intros <;> omega)
    exact MemFrame.refl _ _
  refine ⟨(spill_frame s (sp+v.save) Forest.pushes).trans f ?_,
    slots.frame (spill_ok s (sp+v.save) Forest.pushes) f ?_,⟨?_,?_,?_,?_⟩,?_⟩
  · simp [early,below,Forest.pushes];intros;omega
  · simp [below,Forest.pushes];omega
  all_goals
    rw [e]
    unfold record
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega

theorem earlyWide (f : MemFrame m m1 (early v sp)) : MemFrame m m1 (during v sp) :=
  f.mono (by simp [early,during];intros;omega)

theorem earlySafe (lo : bssEnd+2048 ≤ sp) (f : MemFrame m m1 (early v sp))
    (r : m1.regions=m.regions) (pool : Shared m off) : Shared m1 off := by
  have : 0x200000+0x27db0 ≤ bssEnd ∧ cursor+8 ≤ bssEnd := by decide
  exact pool.pass f r (by simp [early];omega) (by simp [early];omega)

end Verify
end HarnessX86.Process
