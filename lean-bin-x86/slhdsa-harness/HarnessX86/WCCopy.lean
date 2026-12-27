import HarnessX86.WCDecision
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

def readyRegs (j : Part) (s : State) (p len cap : Nat) : Prop :=
  s.regs 5 = BitVec.ofNat 64 len ∧
    (j = .ctx → s.regs 13 = BitVec.ofNat 64 p ∧ s.regs 15 = BitVec.ofNat 64 cap)

theorem fresh.done (h : j.fresh s ptr len cap) : j.readyRegs s ptr len cap :=
  ⟨h.1,fun a => ⟨h.2.1,h.2.2 a⟩⟩

theorem readyRegs.pass (h : j.readyRegs s ptr len cap) (r : saved s t) :
    j.readyRegs t ptr len cap :=
  ⟨r.r5.trans h.1,fun a => ⟨r.r13.trans (h.2 a).1,r.r15.trans (h.2 a).2⟩⟩

def Copy (j : Part) : Prop :=
  ∀ (s : State) (sp a ptr len cap n : Nat), s.rip = BitVec.ofNat 64 j.ready →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs j.arg = BitVec.ofNat 64 n →
    j.fresh s ptr len cap → s.mem.readLE (sp+j.slot) 8 = a →
    bssEnd+8 ≤ sp → sp+40 ≤ 2^47 → a < 2^47 → ptr+len ≤ 2^47 →
    s.mem.accessible (sp-8) 48 true →
    s.mem.accessible 0x227da0 8 false → s.mem.readLE 0x227da0 8 = 0x205990 →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (ptr+len) ∧
      t.regs 6 = BitVec.ofNat 64 a ∧ t.regs 2 = BitVec.ofNat 64 n ∧
      t.regs 3 = s.regs 3 ∧ t.regs 12 = s.regs 12 ∧ t.regs 14 = s.regs 14 ∧
      j.readyRegs t ptr len cap ∧ t.mem = s.mem.writeLE (sp-8) 8 j.copied

theorem copyCtx : Copy .ctx := by
  rintro s sp a ptr len cap n pc h4 h12 ⟨h5,h13,h15⟩ ha lo hi top up hw ga got
  have v := h15 rfl
  simp only [ready,arg,slot,copied,bssEnd,inputBase,inputSize] at pc ha h12 lo ⊢
  janus64_run until [0x205990]
  simp [readyRegs,setRegF,h5,h13,v] <;> repeat' first | apply And.intro | bv_omega

theorem copyMsg : Copy .msg := by
  rintro s sp a ptr len cap n pc h4 h14 ⟨h5,h13,_⟩ ha lo hi top up hw ga got
  simp only [ready,arg,slot,copied,bssEnd,inputBase,inputSize] at pc ha h14 lo ⊢
  janus64_run until [0x205990]
  simp [readyRegs,setRegF,h5] <;> repeat' first | apply And.intro | bv_omega

def Next (j : Part) (t : State) (p len cap : Nat) : Prop :=
  t.regs 5 = BitVec.ofNat 64 len ∧
    (j = .ctx → t.regs 13 = BitVec.ofNat 64 p ∧ t.regs 15 = BitVec.ofNat 64 (cap-len))

def Commit (j : Part) : Prop :=
  ∀ (s : State) (sp ptr len cap n : Nat), s.rip = BitVec.ofNat 64 j.copied →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs j.arg = BitVec.ofNat 64 n →
    j.readyRegs s ptr len cap → len+n ≤ cap → cap ≤ limit →
    sp+24 ≤ 2^47 → s.mem.accessible sp 24 true →
    ReachesRet image (BitVec.ofNat 64 j.finish) s fun t =>
      held s t ∧ j.Next t ptr (len+n) cap ∧ t.mem = s.mem.writeLE (sp+16) 8 (len+n)

theorem commitCtx : Commit .ctx := by
  rintro s sp ptr len cap n pc h4 h12 ⟨h5,r⟩ le hc hd hw
  obtain ⟨h13,h15⟩ := r rfl
  simp only [copied,finish,arg,limit] at pc h12 hc ⊢
  janus64_run until [0x223eff]
  simp [held,Next,setRegF,h13] <;> repeat' first | apply And.intro | rfl | bv_omega

theorem commitMsg : Commit .msg := by
  rintro s sp ptr len cap n pc h4 h14 ⟨h5,_⟩ le hc hd hw
  simp only [copied,finish,arg,limit] at pc h14 hc ⊢
  janus64_run until [0x223f25]
  simp [held,Next,setRegF] <;> repeat' first | apply And.intro | rfl | bv_omega

end Part

end Context
end HarnessX86.Process
