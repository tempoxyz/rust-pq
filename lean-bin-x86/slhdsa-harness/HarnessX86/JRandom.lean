import HarnessX86.JStart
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

/-- Store R, then branch on the actual zero remaining capacity. -/
def Randomizer (v : J) : Prop :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 v.first →
    s.regs 4=BitVec.ofNat 64 z.sp → live v.pre z s → fields v z s.mem →
    120≤z.sp → z.sp%16=0 → z.sp+v.save≤2^47 → ptr+v.n≤z.sp-120 →
    8≤z.fl → z.fl<50000 → s.mem.accessible (z.sp-120) (120+v.save) true →
    s.mem.accessible ptr v.n true → s.mem.readLE (z.sp+v.vec) 8=v.n →
    s.mem.readLE (z.sp+v.vec+8) 8=ptr → s.mem.readLE (z.sp+v.vec+16) 8=0 →
    ReachesRet image 0x208a00 s fun t =>
      request v z t v.n z.fl ∧ live v.mid z t ∧
      t.mem=(Append.update s.mem (z.sp+v.vec) ptr 0 (z.sp+v.r) v.n).writeLE (z.sp-8) 8 v.nextF

macro "js_random " v:term " skip " bad:num " via " st:ident " from " src:num : tactic => `(tactic| (
  rintro s z ptr pc h4 ⟨rf,rp,rh,rt,ro⟩ ⟨mf,mp,mh,mt,mo⟩ lo al hi dst f0 f1 hw hd cap data old
  simp [$v:term,slot,reg,Nat.add_assoc] at rf rp rh rt ro mf mp mh mt mo hi dst hw hd cap data old
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x208a00,$bad]
  all_goals try apply ReachesRet.done rfl
  all_goals first | omega | simp [request,Method.args,live,reg,Append.update,setRegF,rf,rp,rh,rt,ro,mf,mp,mh,mt,mo,Nat.add_assoc]
  all_goals repeat' apply And.intro
  all_goals first | bv_omega | (rw [← $st s.mem (z.sp+$src) ptr] <;> simp only [Nat.add_assoc,Nat.reduceAdd]) ))

theorem random_k16 : Randomizer k16 := by js_random k16 skip 0x2197bf via store16 from 48
theorem random_k24 : Randomizer k24 := by js_random k24 skip 0x21d279 via store24 from 768
theorem random_k32 : Randomizer k32 := by js_random k32 skip 0x220b8d via store32 from 880
theorem random_s16 : Randomizer s16 := by js_random s16 skip 0x20638d via store16 from 528
theorem random_s24 : Randomizer s24 := by js_random s24 skip 0x20c98d via store24 from 400
theorem random_s32 : Randomizer s32 := by js_random s32 skip 0x213f51 via store32 from 592
end Serialize
end HarnessX86.Process
