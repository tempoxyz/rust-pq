import HarnessX86.JConfig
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

/-- First copy uses FORS; second copy uses the hypertree. -/
def J.resume (v : J) (ht : Bool) := if ht then v.nextH else v.nextF
def J.back (v : J) (ht : Bool) := if ht then v.copyH else v.copyF
def J.before (v : J) (ht : Bool) := if ht then v.last else v.mid
def J.after (v : J) (ht : Bool) := if ht then v.exit else v.wait
def Args.src (z : Args) (ht : Bool) := if ht then z.hp else z.fp
def Args.size (z : Args) (ht : Bool) := if ht then z.hl else z.fl
def ready (v : J) (z : Args) (ht : Bool) (s : State) (len cap : Nat) :=
  live (v.after ht) z s ∧ s.regs v.lr=BitVec.ofNat 64 len ∧
  (ht=false → s.regs v.cr=BitVec.ofNat 64 cap)

def Call (v : J) (ht : Bool) : Prop :=
  ∀ (s : State) (z : Args) (ptr cap len : Nat), s.rip=BitVec.ofNat 64 (v.resume ht) →
    s.regs 4=BitVec.ofNat 64 z.sp → live (v.before ht) z s → fields v z s.mem →
    120≤z.sp → z.sp+v.save≤2^47 → HasCopy s.mem → s.mem.accessible (z.sp-120) (120+v.save) true →
    s.mem.readLE (z.sp+v.vec) 8=cap → s.mem.readLE (z.sp+v.vec+8) 8=ptr →
    s.mem.readLE (z.sp+v.vec+16) 8=len →
    ReachesRet image 0x205990 s fun t =>
      ready v z ht t len cap ∧ t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧
      t.regs 7=BitVec.ofNat 64 (ptr+len) ∧ t.regs 6=BitVec.ofNat 64 (z.src ht) ∧
      t.regs 2=BitVec.ofNat 64 (z.size ht) ∧ t.mem=s.mem.writeLE (z.sp-8) 8 (v.back ht)

macro "js_call " v:term : tactic => `(tactic| (
  rintro s z ptr cap len pc h4 ⟨rf,rp,rh,rt,ro⟩ ⟨mf,mp,mh,mt,mo⟩ lo hi ⟨got,copy⟩ wr cc dp ll
  simp [J.before,$v:term,slot,reg,Nat.add_assoc] at rf rp rh rt ro mf mp mh mt mo hi wr cc dp ll
  janus64_run until [0x205990]
  all_goals
    simp [ready,J.after,J.back,Args.src,Args.size,live,reg,setRegF,rf,rp,rh,rt,ro,mf,mp,mh,mt,mo,cc,dp,ll]
    repeat' apply And.intro
    all_goals bv_omega))

theorem fors_k16 : Call k16 false := by js_call k16
theorem ht_k16 : Call k16 true := by js_call k16
theorem fors_k24 : Call k24 false := by js_call k24
theorem ht_k24 : Call k24 true := by js_call k24
theorem fors_k32 : Call k32 false := by js_call k32
theorem ht_k32 : Call k32 true := by js_call k32
theorem fors_s16 : Call s16 false := by js_call s16
theorem ht_s16 : Call s16 true := by js_call s16
theorem fors_s24 : Call s24 false := by js_call s24
theorem ht_s24 : Call s24 true := by js_call s24
theorem fors_s32 : Call s32 false := by js_call s32
theorem ht_s32 : Call s32 true := by js_call s32
end Serialize
end HarnessX86.Process
