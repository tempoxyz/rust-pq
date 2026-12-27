import HarnessX86.VConfig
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

variable {w h baseS : Nat}

def keeper (v : V) (s : State) (baseS w i T L : Nat) : Prop :=
  s.regs v.sr = BitVec.ofNat 64 baseS ∧ s.regs v.xr = BitVec.ofNat 64 w ∧
  s.regs v.ir = BitVec.ofNat 64 i ∧ s.regs 5 = BitVec.ofNat 64 T ∧ s.regs v.lr = BitVec.ofNat 64 L

def live (v : V) (s : State) (sp baseS w i x T L : Nat) : Prop :=
  s.regs 4 = BitVec.ofNat 64 sp ∧ s.regs 1 = BitVec.ofNat 64 x ∧ keeper v s baseS w i T L

def argsMem (v : V) (sp i T : Nat) (m : Memory) :=
  (((m.writeLE (sp-16) 8 i).writeLE (sp-24) 8 T).writeLE (sp-32) 8 seed).writeLE (sp-40) 8 v.back

def waitRegs (v : V) (s : State) (baseS w i x T : Nat) : Prop :=
  s.regs v.sr = BitVec.ofNat 64 baseS ∧ s.regs v.xr = BitVec.ofNat 64 w ∧
  s.regs v.ir = BitVec.ofNat 64 i ∧ s.regs 5 = BitVec.ofNat 64 T ∧ s.regs 14 = BitVec.ofNat 64 x

def Launch (v : V) : Prop :=
  ∀ (s : State) (sp baseS w i x T L h n : Nat), s.rip = BitVec.ofNat 64 v.loop →
    live v s sp baseS w i x T L → 40 ≤ sp → sp+v.frame ≤ 2^47 → x+w ≤ n → n < 2^32 →
    baseS+n ≤ 2^47 → i < 2^32 → T < 2^64 → L < 2^32 → h ≤ 9 →
    s.mem.accessible (sp-40) (40+v.frame) true →
    s.mem.readLE (sp+v.hp) 8 = h → s.mem.readLE (sp+v.span) 8 = n →
    ReachesRet image (BitVec.ofNat 64 v.r.pc) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-40) ∧ t.regs 7 = BitVec.ofNat 64 (sp+v.tmp) ∧
      t.regs 6 = BitVec.ofNat 64 h ∧ t.regs 2 = BitVec.ofNat 64 L ∧
      t.regs 1 = BitVec.ofNat 64 (baseS+x) ∧ t.regs 8 = BitVec.ofNat 64 w ∧
      t.regs 9 = BitVec.ofNat 64 (sp+v.node) ∧ waitRegs v t baseS w i (x+w) T ∧
      t.mem = argsMem v sp i T s.mem

macro "v_launch " a:term " with " b:term : tactic => `(tactic| (
  rintro s sp baseS w i x T L h n pc ⟨h4,h1,hb,hw,hi,ht,hl⟩ lo top le small lim bi bt bl bh wr hhp hn
  simp only [$a:term,$b:term,V.frame,Nat.reduceAdd] at hb hw hi hl pc top wr hhp hn ⊢
  janus64_run
  all_goals
    simp [waitRegs,argsMem,setRegF,hb,hw,hi,ht,seed,inputBase,Nat.mod_eq_of_lt bt,Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem launch16 : Launch v16 := by v_launch v16 with Recovery.v16
theorem launch24 : Launch v24 := by v_launch v24 with Recovery.v24
theorem launch32 : Launch v32 := by v_launch v32 with Recovery.v32

end Verify
end HarnessX86.Process
