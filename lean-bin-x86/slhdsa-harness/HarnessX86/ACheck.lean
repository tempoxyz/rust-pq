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

def Check (q : Site) : Prop :=
  ∀ (s : State) (sp ptr len cap : Nat), s.rip = BitVec.ofNat 64 q.pc →
    s.regs 4 = BitVec.ofNat 64 sp → inputs q s sp ptr len →
    120 ≤ sp → sp+640 ≤ 2^47 → len ≤ cap → cap ≤ limit →
    s.mem.accessible (sp-120) 760 true → s.mem.readLE (sp+q.d) 8 = cap →
    ReachesRet image (BitVec.ofNat 64 (if cap < len+q.n then 0x208a00 else q.put)) s fun t =>
      saved s t ∧ if cap < len+q.n then
        t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+q.d) ∧
        Method.reserve8.args t len q.n ∧ t.mem = s.mem.writeLE (sp-8) 8 q.ret
      else t.regs 4 = BitVec.ofNat 64 sp ∧ prior q t sp ptr len ∧ t.mem = s.mem

def Resume (q : Site) : Prop :=
  ∀ (s : State) (sp ptr len : Nat), s.rip = BitVec.ofNat 64 q.ret →
    s.regs 4 = BitVec.ofNat 64 sp → sp+640 ≤ 2^47 → s.mem.accessible sp 640 true →
    s.mem.readLE (sp+q.d+8) 8 = ptr → s.mem.readLE (sp+q.d+16) 8 = len →
    ReachesRet image (BitVec.ofNat 64 q.put) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ prior q t sp ptr len ∧ keep q s t ∧ t.mem = cachePtr q sp ptr s.mem

macro "app_check " q:term " at " dst:num : tactic => `(tactic| (
  rintro s sp ptr len cap pc h4 ⟨p0,p2,x2,x0,aux⟩ lo hi le top hw size
  simp [limit] at p0 p2 x2 x0 aux size top ⊢
  janus64_run until [0x208a00,$dst]
  all_goals
    by_cases need : cap < len+($q).n
    all_goals
      simp only [$q:term] at need
      first | (rw [ite_eq_left need];apply ReachesRet.done rfl)
            | (rw [ite_eq_right need];apply ReachesRet.done rfl)
            | omega
      all_goals simp [prior,saved,setRegF,need,h4,Method.args,p0,p2,x2,x0,aux] <;> try bv_omega))

macro "app_resume " dst:num : tactic => `(tactic| (
  intro s sp ptr len pc h4 top hw hp hl
  have hb : ptr < 2^64 := by rw [←hp];exact readLE_lt ..
  simp [Nat.add_assoc] at hp hl
  janus64_run until [$dst]
  all_goals simp [prior,keep,cachePtr,setRegF,h4,hp,hl]
  all_goals first | (rw [readLE_writeLE_self];omega) | (intros <;> simp_all [setRegF])))

theorem checkSecret16 : Check secret16 := by app_check secret16 at 0x21a1f9
theorem resumeSecret16 : Resume secret16 := by app_resume 0x21a1f9
theorem checkSibling16 : Check sibling16 := by app_check sibling16 at 0x21a26e
theorem resumeSibling16 : Resume sibling16 := by app_resume 0x21a26e
theorem checkChain16 : Check chain16 := by app_check chain16 at 0x219d72
theorem resumeChain16 : Resume chain16 := by app_resume 0x219d72
theorem checkXmss16 : Check xmss16 := by app_check xmss16 at 0x219e6f
theorem resumeXmss16 : Resume xmss16 := by app_resume 0x219e6f

end Append
end HarnessX86.Process
