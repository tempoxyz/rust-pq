import HarnessX86.ASite
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Append
open Arena
variable {m m1 m2 : Memory} {sp d origin credit ptr cap off n a len ret : Nat}
  {s t u : State} {rs : List (Nat × Nat)} {xs ys : Bytes}
variable {q : Site}

def Put (q : Site) : Prop :=
  ∀ (s : State) (sp ptr len : Nat), s.rip = BitVec.ofNat 64 q.put →
    s.regs 4 = BitVec.ofNat 64 sp → prior q s sp ptr len → sp%16=0 → bssEnd ≤ sp → sp+640 ≤ 2^47 →
    ptr+len+q.n ≤ cursor → s.mem.accessible sp 640 true → s.mem.accessible (ptr+len) q.n true →
    s.mem.readLE (sp+q.d+8) 8 = ptr →
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      live q s t sp ptr (len+q.n) ∧ t.mem = update s.mem (sp+q.d) ptr len (sp+q.src) q.n

macro "app_put " dst:num " via " st:ident src:num : tactic => `(tactic| (
  rintro s sp ptr len pc h4 ⟨lr,p0,p2⟩ al lo top b hw hd hp
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  have eb : cursor+8 ≤ bssEnd ∧ bssEnd+640 ≤ 2^47 := by decide
  simp [Nat.add_assoc] at lr p0 p2 b hd hp
  janus64_run [align,al] until [$dst]
  all_goals simp [live,keep,reload,update,setRegF,lr,h4,p0,p2,hp]
  all_goals simp only [← $st s.mem (sp+$src) (ptr+len),Nat.add_assoc,Nat.reduceAdd]
  all_goals try simp [or_imp,forall_and,and_imp]
  all_goals bv_omega))

theorem putSecret16 : Put secret16 := by app_put 0x21a20f via store16 456
theorem putSibling16 : Put sibling16 := by app_put 0x21a289 via store16 160
theorem putChain16 : Put chain16 := by app_put 0x219d9e via store16 160
theorem putXmss16 : Put xmss16 := by app_put 0x219e90 via store16 512

end Append
end HarnessX86.Process
