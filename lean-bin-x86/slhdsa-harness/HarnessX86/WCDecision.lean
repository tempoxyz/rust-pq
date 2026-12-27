import HarnessX86.WCStart
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

namespace Part
variable {j : Part}

def fresh (j : Part) (s : State) (p len cap : Nat) : Prop :=
  s.regs 5 = BitVec.ofNat 64 len ∧ s.regs 13 = BitVec.ofNat 64 p ∧
    (j = .ctx → s.regs 15 = BitVec.ofNat 64 cap)

def Test (j : Part) : Prop :=
  ∀ (s : State) (ptr cap len n : Nat), s.rip = BitVec.ofNat 64 j.head →
    s.regs 13 = BitVec.ofNat 64 ptr → s.regs j.arg = BitVec.ofNat 64 n →
    j.entry s len cap → len+n ≤ cap → cap ≤ limit →
    ReachesRet image (BitVec.ofNat 64 (if n=0 then j.copied else j.ready)) s fun t =>
      held s t ∧ j.fresh t ptr len cap ∧ t.mem = s.mem

theorem testCtx : Test .ctx := by
  rintro s ptr cap len n pc h13 h12 ⟨rfl,h15⟩ le hi
  simp only [head,arg,copied,ready,limit] at h12 pc hi ⊢
  janus64_run until [0x223ef4,0x223ee0,0x223f55]
  all_goals first | bv_omega | simp [held,fresh,setRegF,h13,h15]

theorem testMsg : Test .msg := by
  rintro s ptr cap len n pc h13 h14 ⟨h5,h15⟩ le hi
  simp only [head,arg,copied,ready,limit] at h14 pc hi ⊢
  janus64_run until [0x223f1d,0x223f09,0x223f83]
  all_goals first | bv_omega | simp [held,fresh,h13,h5]

def Need (j : Part) : Prop :=
  ∀ (s : State) (sp cap len n : Nat), s.rip = BitVec.ofNat 64 j.head →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs j.arg = BitVec.ofNat 64 n →
    j.entry s len cap → len ≤ cap → cap < len+n → len+n ≤ limit →
    8 ≤ sp → sp ≤ 2^47 → s.mem.accessible (sp-8) 8 true →
    ReachesRet image 0x208a00 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 sp ∧
      Method.args .reserve8 t len n ∧ saved s t ∧ t.mem = s.mem.writeLE (sp-8) 8 j.resized

theorem needCtx : Need .ctx := by
  rintro s sp cap len n pc h4 h12 ⟨rfl,h15⟩ le lt hi lo hs hw
  simp only [head,arg,resized,limit] at h12 pc hi ⊢
  janus64_run until [0x208a00,0x223ed6]
  all_goals first | bv_omega | (simp [Method.args,saved,setRegF,h12] <;> bv_omega)

theorem needMsg : Need .msg := by
  rintro s sp cap len n pc h4 h14 ⟨h5,h15⟩ le lt hi lo hs hw
  simp only [head,arg,resized,limit] at h14 pc hi ⊢
  janus64_run until [0x208a00,0x223f04]
  all_goals first | bv_omega | (simp [Method.args,saved,setRegF,h14,h5] <;> bv_omega)

def Resume (j : Part) : Prop :=
  ∀ (s : State) (sp ptr cap len : Nat), s.rip = BitVec.ofNat 64 j.resized →
    s.regs 4 = BitVec.ofNat 64 sp → s.mem.readLE sp 8 = cap → s.mem.readLE (sp+8) 8 = ptr →
    s.mem.readLE (sp+16) 8 = len → sp+24 ≤ 2^47 → len ≤ cap → cap ≤ limit →
    ptr < 2^47 → s.mem.accessible sp 24 true →
    ReachesRet image (BitVec.ofNat 64 j.ready) s fun t =>
      held s t ∧ j.fresh t ptr len cap ∧ t.mem = s.mem

theorem resumeCtx : Resume .ctx := by
  intro s sp ptr cap len pc h4 hc hp hl hs le hi hu hw
  simp only [resized,ready,limit] at pc hi ⊢
  janus64_run until [0x223ee0]
  simp [held,fresh,setRegF]

theorem resumeMsg : Resume .msg := by
  intro s sp ptr cap len pc h4 hc hp hl hs le hi hu hw
  simp only [resized,ready,limit] at pc hi ⊢
  janus64_run until [0x223f09]
  simp [held,fresh,setRegF]

end Part

end Context
end HarnessX86.Process
