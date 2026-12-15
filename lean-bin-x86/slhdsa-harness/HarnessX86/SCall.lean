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

abbrev S.root (v : S) := v.save-v.n
abbrev S.leafReg (v : S) := if v.n=16 then 13 else 14
abbrev S.fptr (v : S) := if v.n=32 then 792 else v.tmp

def callM (v : S) (sp ptr len : Nat) (m : Memory) :=
  let m := if v.n=32 then m.writeLE (sp+792) 8 ptr else m
  let m := (m.writeLE (sp-16) 8 (sp+v.ad)).writeLE (sp-24) 8 (sp+v.pk)
  (m.writeLE (sp-32) 8 len).writeLE (sp-40) 8 v.ht

def resume (v : S) (s : State) (T L param ptr len out : Nat) :=
  s.regs 15=BitVec.ofNat 64 T ∧ s.regs v.leafReg=BitVec.ofNat 64 L ∧
  s.regs 12=BitVec.ofNat 64 param ∧ s.regs 3=BitVec.ofNat 64 len ∧
  s.regs 5=BitVec.ofNat 64 (if v.n=32 then out else ptr)

def ToRoot (v : S) : Prop :=
  ∀ (z : Args) (s : State) (param ptr len out bytes : Nat), s.rip = BitVec.ofNat 64 v.stop →
    Regs v z s ptr len → reload v z s → 40 ≤ z.sp → z.sp+v.save ≤ 2^47 →
    z.a ≤ 14 → ptr < 2^47 → bytes ≤ 64 → s.mem.accessible (z.sp-40) (40+v.save) true →
    s.mem.readLE (z.sp+v.par) 8 = param → s.mem.readLE (z.sp+v.kp) 8 = z.kp →
    s.mem.readLE (z.sp+v.out) 8 = out → s.mem.readLE (z.sp+v.md) 8 = z.md →
    s.mem.readLE (z.sp+v.a) 8 = z.a → s.mem.readLE (z.sp+v.k) 8 = z.k →
    s.mem.readLE (z.sp+v.len) 8 = bytes →
    ReachesRet image (BitVec.ofNat 64 v.v.f.pc) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-40) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+v.root) ∧
      t.regs 6 = BitVec.ofNat 64 z.a ∧ t.regs 2 = BitVec.ofNat 64 z.k ∧
      t.regs 1 = BitVec.ofNat 64 ptr ∧ t.regs 8 = BitVec.ofNat 64 len ∧
      t.regs 9 = BitVec.ofNat 64 z.md ∧ resume v t z.tree z.kp param ptr len out ∧
      t.mem = callM v z.sp ptr bytes s.mem

macro "sf_recover " v:term " until " dest:num : tactic => `(tactic| (
  rintro z s param ptr len out bytes pc ⟨h4,h3,pr,ht,ha⟩ rel lo hi al ph sz hw par kp out0 md a k dl
  simp [reload,$v:term] at rel hi hw pr ha par kp out0 md a k dl
  janus64_run until [$dest]
  all_goals
    simp [resume,S.root,S.leafReg,callM,setRegF,h3,pr,ht,ha,rel,
      Nat.mod_eq_of_lt (by omega : ptr<18446744073709551616),Nat.mod_eq_of_lt (by omega : bytes<18446744073709551616)]
    repeat' apply And.intro
    all_goals first | bv_omega | (congr 1 <;> omega)))

theorem root16 : ToRoot s16 := by sf_recover s16 until 0x21af90
theorem root24 : ToRoot s24 := by sf_recover s24 until 0x21e510
theorem root32 : ToRoot s32 := by sf_recover s32 until 0x221e50

end SignF
end HarnessX86.Process
