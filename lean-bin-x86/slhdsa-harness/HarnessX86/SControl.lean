import HarnessX86.SEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Begin (v : S) : Prop :=
  ∀ (z : Args) (s : State) (i ptr len : Nat), s.rip = BitVec.ofNat 64 v.secret.done →
    Regs v z s ptr len → Tag v s i → Spill v z s.mem i → z.a ≤ 14 →
    z.sp+v.save ≤ 2^47 → s.mem.accessible z.sp v.save true → s.mem.readLE (z.sp+v.a) 8 = z.a →
    ReachesRet image (BitVec.ofNat 64 v.path) s fun t =>
      Row v z t i ptr len ∧ Counters v z t i 0 ∧ t.mem = s.mem

def More (v : S) : Prop :=
  ∀ (z : Args) (s : State) (i j ptr len : Nat), s.rip = BitVec.ofNat 64 v.sibling.done →
    Regs v z s ptr len → Counters v z s i j → Spill v z s.mem i → reload v z s →
    j < z.a → z.a ≤ 14 → z.sp+v.save ≤ 2^47 → s.mem.accessible z.sp v.save true →
    ReachesRet image (BitVec.ofNat 64 (if j+1=z.a then v.back else v.path)) s fun t =>
      Row v z t i ptr len ∧ Counters v z t i (j+1) ∧ reload v z t ∧ t.mem = s.mem

def Turn (v : S) : Prop :=
  ∀ (z : Args) (s : State) (i ptr len : Nat), s.rip = BitVec.ofNat 64 v.back →
    Row v z s i ptr len → reload v z s → i < z.k → z.k ≤ 35 →
    z.sp+v.save ≤ 2^47 → s.mem.accessible z.sp v.save true → s.mem.readLE (z.sp+v.k) 8 = z.k →
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.k then v.stop else v.row)) s fun t =>
      Row v z t (i+1) ptr len ∧ reload v z t ∧ t.mem = s.mem

macro "sf_begin " v:term " to " hd:num : tactic => `(tactic| (
  rintro z s i ptr len pc ⟨h4,h3,pr,h15,h13⟩ tag spill al top wr ha
  simp [Tag,Spill,$v:term] at top wr ha tag spill pr h13
  janus64_run until [$hd]
  all_goals
    simp [Row,Regs,Track,Counters,Tag,setRegF,h4,h3,pr,h15,h13,tag]
    all_goals bv_omega))

macro "sf_more " v:term " to " hd:num fin:num : tactic => `(tactic| (
  rintro z s i j ptr len pc ⟨h4,h3,pr,h15,h13⟩ ⟨tag,hj,hw⟩ spill rel jl al top wr
  simp [Tag,Spill,reload,$v:term] at top wr tag spill pr h13 hj hw rel ⊢
  janus64_run until [$hd,$fin]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    simp [Row,Regs,Track,Counters,Tag,reload,setRegF,h4,h3,pr,h15,h13,tag,rel,hj,hw]
    all_goals (repeat' apply And.intro)
    all_goals bv_omega))

macro "sf_turn " v:term " to " hd:num fin:num : tactic => `(tactic| (
  rintro z s i ptr len pc ⟨⟨h4,h3,pr,h15,h13⟩,h2⟩ rel il kl top wr hk
  simp only [$v:term] at top wr hk pr h13 rel ⊢
  janus64_run until [$hd,$fin]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    simp [Row,Regs,Track,reload,setRegF,h4,h3,pr,h15,h13,h2]
    all_goals first | exact rel | (simp [reload] at rel;assumption) | bv_omega))

theorem begin16 : Begin s16 := by sf_begin s16 to 0x21a220
theorem more16 : More s16 := by sf_more s16 to 0x21a220 0x21a150
theorem turn16 : Turn s16 := by sf_turn s16 to 0x21a15e 0x21a2f4
theorem begin24 : Begin s24 := by sf_begin s24 to 0x21ddd0
theorem more24 : More s24 := by sf_more s24 to 0x21ddd0 0x21dcf0
theorem turn24 : Turn s24 := by sf_turn s24 to 0x21dcfe 0x21dec1
theorem begin32 : Begin s32 := by sf_begin s32 to 0x221710
theorem more32 : More s32 := by sf_more s32 to 0x221710 0x221630
theorem turn32 : Turn s32 := by sf_turn s32 to 0x22163e 0x2217fb

end SignF
end HarnessX86.Process
