import HarnessX86.CConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Pad (r : C) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.pad → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs r.ar = BitVec.ofNat 64 (sp+r.aa) → 248 ≤ sp → sp+r.v.save ≤ 2^47 →
    s.mem.accessible (sp-248) (248+r.v.save) true →
    s.mem.readLE (sp+r.aa+200) 8 = r.n+32+r.n →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.aa) ∧
      saved s t ∧ t.mem = (pad s.mem (sp+r.aa) (r.n+32+r.n)).writeLE (sp-8) 8 r.perm

def Clean (r : C) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.ba → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+r.v.save ≤ 2^47 → s.mem.accessible sp r.v.save true →
    ReachesRet image (BitVec.ofNat 64 r.pad) s fun t =>
      t.regs = s.regs ∧ MemFrame s.mem t.mem [(sp+r.tmp,sp+r.tmp+r.n)] ∧
      sponge t.mem (sp+r.aa) = sponge s.mem (sp+r.aa)

macro "sc_pad " v:term : tactic => `(tactic| (
  intro s sp pc h4 har lo up hw hm
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at har up hw hm ⊢
  janus64_run until [0x21a3c0]
  refine ⟨by bv_omega,by simp [saved,setRegF],?_⟩
  rw [Recovery.pad_word _ _ _ (by decide)]
  rfl))

theorem pad16 : Pad c16 := by sc_pad c16
theorem pad24 : Pad c24 := by sc_pad c24
theorem pad32 : Pad c32 := by sc_pad c32

theorem clean16 : Clean c16 := by
  intro s sp pc _ _ _ _
  exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _,rfl⟩


theorem clean24 : Clean c24 := by
  intro s sp pc h4 al hs hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  dsimp only [c24,SignF.s24] at hs hw ⊢
  janus64_run [align,al] until [0x21d7dd]
  have f : MemFrame s.mem ((s.mem.writeLE (sp+176) 16 0).writeLE (sp+192) 8 0)
      [(sp+176,sp+176+24)] := by
    repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  exact ⟨f,sponge_frame f _ (by simp)⟩

theorem clean32 : Clean c32 := by
  intro s sp pc h4 al hs hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  dsimp only [c32,SignF.s32] at hs hw ⊢
  janus64_run [align,al] until [0x2210f9]
  have f : MemFrame s.mem ((s.mem.writeLE (sp+160) 16 0).writeLE (sp+144) 16 0)
      [(sp+144,sp+144+32)] := by
    repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  exact ⟨f,sponge_frame f _ (by simp)⟩


end SignChain
end HarnessX86.Process
