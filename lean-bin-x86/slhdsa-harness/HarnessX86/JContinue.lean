import HarnessX86.JStart
import HarnessX86.JCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize
open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Continue (v : J) : Prop :=
  ∀ (s : State) (z : Args) (len : Nat), s.rip=BitVec.ofNat 64 v.copyF →
    s.regs 4=BitVec.ofNat 64 z.sp → ready v z false s len (len+z.fl) → fields v z s.mem →
    120≤z.sp → z.sp+v.save≤2^47 → len+z.fl≤50000 → 8≤z.hl → z.hl≤50000 →
    s.mem.accessible (z.sp-120) (120+v.save) true →
    ReachesRet image 0x208a00 s fun t =>
      request v z t (len+z.fl) z.hl ∧ live v.last z t ∧
      t.mem=(s.mem.writeLE (z.sp+v.vec+16) 8 (len+z.fl)).writeLE (z.sp-8) 8 v.nextH

macro "js_continue " v:term " skip " bad:num : tactic => `(tactic| (
  rintro s z len pc h4 ⟨⟨rf,rp,rh,rt,ro⟩,lr,cap⟩ ⟨mf,mp,mh,mt,mo⟩ lo hi lim hl hu wr
  simp [J.after,$v:term,slot,reg] at rf rp rh rt ro mf mp mh mt mo lr cap hi wr
  have eq : BitVec.ofNat 64 len + BitVec.ofNat 64 z.fl=BitVec.ofNat 64 (len+z.fl) := by bv_omega
  janus64_run [eq] until [0x208a00,$bad]
  all_goals try apply ReachesRet.done rfl
  all_goals first | omega | simp [request,Method.args,live,reg,setRegF,rf,rp,rh,rt,ro,mf,mp,mh,mt,mo,lr,eq,Nat.add_assoc,
    Nat.mod_eq_of_lt (show len+z.fl<18446744073709551616 by omega)]
  all_goals repeat' apply And.intro
  all_goals bv_omega))

theorem continue_k16 : Continue k16 := by js_continue k16 skip 0x2197ee
theorem continue_k24 : Continue k24 := by js_continue k24 skip 0x21d2a5
theorem continue_k32 : Continue k32 := by js_continue k32 skip 0x220bbe
theorem continue_s16 : Continue s16 := by js_continue s16 skip 0x2063bb
theorem continue_s24 : Continue s24 := by js_continue s24 skip 0x20c9c3
theorem continue_s32 : Continue s32 := by js_continue s32 skip 0x213f87
end Serialize
end HarnessX86.Process
