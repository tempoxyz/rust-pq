import HarnessX86.VCompare
import HarnessX86.VLaunch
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

def given (v : V) (s : State) (w size T L : Nat) : Prop :=
  s.regs v.xr = BitVec.ofNat 64 w ∧ s.regs 15 = BitVec.ofNat 64 size ∧
  s.regs 5 = BitVec.ofNat 64 T ∧ s.regs v.lr = BitVec.ofNat 64 L

def Begin (v : V) : Prop :=
  ∀ (s : State) (sp w size T L d : Nat), s.rip = BitVec.ofNat 64 v.ft →
    s.regs 4 = BitVec.ofNat 64 (sp-32) → given v s w size T L → 32 ≤ sp →
    sp+v.frame ≤ 2^47 → s.mem.accessible sp v.frame true →
    s.mem.readLE (sp+v.dl) 8 = d → 0 < d → d ≤ 22 →
    ReachesRet image (BitVec.ofNat 64 v.loop) s fun t =>
      live v t sp (v.fs+size) w 0 0 T L ∧ t.mem = s.mem

macro "v_begin " a:term " to " q:num off:num : tactic => `(tactic| (
  rintro s sp w size T L d pc h4 ⟨x,k,ht,hl⟩ lo top wr hd hp du
  simp only [$a:term,V.frame,Nat.reduceAdd] at top wr hd hl x
  have eq : sp-32+$off=sp+($a).dl := by simp [$a:term];omega
  janus64_run [eq] until [$q]
  all_goals
    simp [live,keeper,seed,inputBase,V.fs,V.signature,$a:term,setRegF,x,k,ht,h4,hl]
    repeat' apply And.intro
    all_goals bv_omega))

theorem begin16 : Begin v16 := by v_begin v16 to 0x2245f0 72
theorem begin24 : Begin v24 := by v_begin v24 to 0x224b50 128
theorem begin32 : Begin v32 := by v_begin v32 to 0x225280 128

def Return (v : V) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 v.ep →
    t.regs 4 = BitVec.ofNat 64 sp → sp+v.frame ≤ 2^47 → ret < 2^47 →
    t.mem.accessible (sp+v.save) 56 true → slots s t.mem (sp+v.save) Forest.pushes →
    t.mem.readLE (sp+v.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+v.frame) ∧ saved s u ∧ u.mem = t.mem ∧ u.regs 0 = t.regs 0

macro "v_return " a:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [V.frame,$a:term,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem return16 : Return v16 := by v_return v16
theorem return24 : Return v24 := by v_return v24
theorem return32 : Return v32 := by v_return v32

end Verify
end HarnessX86.Process
