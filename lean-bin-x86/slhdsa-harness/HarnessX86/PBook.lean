import HarnessX86.PEnter
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

theorem enter (h : Real c) : Enter c := by
  rcases h with rfl|rfl|rfl
  · exact enter16
  · exact enter24
  · exact enter32

theorem initial (h : Real c) (e : Valid z c s.mem) (m : t.mem=initMem c z s v) :
    MemFrame s.mem t.mem [(z.sp,z.sp+c.acc+48)] ∧ slots s t.mem (z.sp+c.acc) pushes ∧
      Book c z t.mem v := by
  have b := e.top
  have left := e.firstHi
  have right := e.lastHi
  have ht := e.countLt
  have g : MemFrame (spill s (z.sp+c.acc) pushes) t.mem [(z.sp,z.sp+c.acc)] := by
    rw [m]
    rcases h with rfl|rfl|rfl
    all_goals
      simp [initMem,initMem16,initMem24,initMem32,saveMem,b16,b24,b32]
      iterate 12 apply memFrame_write_in _ _ _ _ (by
        simp [Code.acc,Code.target,rd20a7e0,rd210bc0,rd217350] <;> intros <;> omega)
      exact MemFrame.refl _ _
  refine ⟨(spill_frame _ _ _).trans g (by simp [pushes];intros;omega),
    (spill_ok _ _ _).frame g (by simp),?_,?_⟩
  · intro i hi
    have h8 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rw [m]
    rcases h with rfl|rfl|rfl <;> rcases h8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      simp [Code.keyAt,initMem,b16,b24,b32,initMem16,initMem24,initMem32,saveMem]
      simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Nat.reducePow,Seed.trim32]
  · rw [m]
    rcases h with rfl|rfl|rfl
    all_goals
      simp [Args,args16,args24,args32,initMem,b16,b24,b32,initMem16,initMem24,initMem32,saveMem]
      simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,
        Nat.mod_eq_of_lt (show z.total<256^8 by omega),Nat.mod_eq_of_lt (show z.last<256^8 by omega),
        Nat.mod_eq_of_lt (show z.first<256^8 by omega),Nat.mod_eq_of_lt (show z.blocks<256^8 by omega),true_and]

end Sha.Portable
end HarnessX86.Process
