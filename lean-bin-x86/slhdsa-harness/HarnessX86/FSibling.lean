import HarnessX86.FScope
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def GetSibling (f : F) : Prop :=
  ∀ (s : State) (sp a len i h : Nat), s.rip = BitVec.ofNat 64 f.climb → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs f.hreg = BitVec.ofNat 64 h → s.mem.readLE (sp+40) 8 = i →
    s.mem.readLE (sp+f.sig) 8 = a → s.mem.readLE (sp+f.len) 8 = len →
    i+h < 525 → (i+h)*f.n+f.n ≤ len → a+len ≤ 2^47 → sp%16=0 → sp+f.acc ≤ 2^47 →
    (a+len ≤ sp ∨ sp+f.acc ≤ a) →
    s.mem.accessible sp f.acc true → s.mem.accessible (a+(i+h)*f.n) f.n false →
    ReachesRet image (BitVec.ofNat 64 f.load) s fun t =>
      saved s t ∧ t.regs 4 = s.regs 4 ∧ t.regs f.hreg = s.regs f.hreg ∧
      t.mem = copyMem s.mem (sp+f.y) (a+(i+h)*f.n) f.n

macro "f_sib " v:term " to " stop:num bad:num " by " st:ident dst:num n:num : tactic => `(tactic| (
  intro s sp a len i h pc h4 hh hi hs hl small ok hi' al top away hw hr
  simp only [$v:term] at hh hs hl ok top away hw hr
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  have s24 : ((i+h)*8+(i+h)*16) = (i+h)*24 := by omega
  janus64_run [align,al,s24] until [$stop,$bad]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals simp [saved,setRegF,$v:term]
  all_goals try rw [s24]
  all_goals exact $st s.mem (a+(i+h)*$n) (sp+$dst)))

theorem get16 : GetSibling f16 := by f_sib f16 to 0x21b292 0x21ba39 by store16 368 16
theorem get24 : GetSibling f24 := by f_sib f24 to 0x21e8a4 0x21f18d by store24 624 24
theorem get32 : GetSibling f32 := by f_sib f32 to 0x22217f 0x222a5a by store32 624 32

end Forest
end HarnessX86.Process
