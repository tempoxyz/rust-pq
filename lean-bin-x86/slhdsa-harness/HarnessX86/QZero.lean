import HarnessX86.ESeed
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

/-- Only the memory footprint of the initial clear is needed. The subsequent
    loop overwrites every byte of every occupied block. -/
def Clears (a b : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 a → s.regs 4=BitVec.ofNat 64 sp →
    sp%16=0 → sp+4304≤2^47 → s.mem.accessible sp 4304 true →
    ReachesRet image (BitVec.ofNat 64 b) s fun t =>
      t.regs=s.regs ∧ t.xmm=s.xmm ∧ MemFrame s.mem t.mem [(sp+16,sp+4304)]

theorem Clears.trans {a b d : Nat} (f : Clears a b) (g : Clears b d) : Clears a d := by
  intro s sp pc h4 al hi hw
  refine chain (f s sp pc h4 al hi hw) ?_
  rintro t tp ⟨r,x,m⟩
  refine (g t sp tp (by rw [r,h4]) al hi ((m.accessible _ _ _).trans hw)).mono ?_
  rintro u ⟨r',x',m'⟩
  exact ⟨r'.trans r,x'.trans x,m.trans m' (fun _ _ q => ⟨q,q⟩)⟩

macro "part_clear " pc:term " count " k:num : tactic => `(tactic| (
  intro s sp hp h4 al hi hw
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$pc:term]
  iterate $k:num apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _))

end Sha.Keys
end HarnessX86.Process
