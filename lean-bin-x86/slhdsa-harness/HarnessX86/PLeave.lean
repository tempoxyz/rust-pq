import HarnessX86.PLoop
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

def Return (c : Code) :=
  ∀ (s t : State) (sp ret : Nat), t.rip=BitVec.ofNat 64 c.done →
    t.regs 4=BitVec.ofNat 64 sp → sp+c.frame≤2^47 → ret<2^47 →
    t.mem.accessible (sp+c.acc) 56 true → slots s t.mem (sp+c.acc) pushes →
    t.mem.readLE (sp+c.acc+48) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+c.frame) ∧ saved s u ∧ u.mem=t.mem

macro "portable_ret " v:term " atPC " r:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Code.frame,Code.acc,Code.target,$v:term,$r:term,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs pc ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem ret16 : Return b16 := by portable_ret b16 atPC rd20a7e0
theorem ret24 : Return b24 := by portable_ret b24 atPC rd210bc0
theorem ret32 : Return b32 := by portable_ret b32 atPC rd217350

theorem leave (h : Real c) : Return c := by
  rcases h with rfl|rfl|rfl
  · exact ret16
  · exact ret24
  · exact ret32

end Sha.Portable
end HarnessX86.Process
