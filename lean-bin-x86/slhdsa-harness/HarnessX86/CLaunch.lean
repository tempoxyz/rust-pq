import HarnessX86.CFront
import HarnessX86.WPrf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Launch (r : C) (pc : Nat) : Prop :=
  ∀ (s : State) (z : Args) (i : Nat), s.rip=BitVec.ofNat 64 pc → Row r z s i →
    s.regs 0=BitVec.ofNat 64 i → i<256 → z.layer<2^32 → z.kp<2^32 → z.tree<2^64 →
    8 ≤ z.sp → z.sp+r.v.save ≤ 2^47 → s.mem.accessible (z.sp-8) (8+r.v.save) true →
    s.mem.readLE (z.sp+r.leaf) 8=z.kp →
    ReachesRet image (BitVec.ofNat 64 r.v.node.one.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+r.x) ∧
      t.regs 6 = BitVec.ofNat 64 (z.sp+r.v.pk) ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+r.aa) ∧
      t.regs 1 = BitVec.ofNat 64 (z.sp+r.v.sk) ∧ saved s t ∧
      t.mem = (W.prfAddr s.mem (z.sp+r.aa) z.forW i).writeLE (z.sp-8) 8 r.derive

macro "sc_launch " v:term " until " head:num : tactic => `(tactic| (
  rintro s z i pc ⟨h4,ha,ht,hi,hl,hk⟩ h0 il bl bk bt lo up hw leaf
  simp [$v:term] at ha hi hl hk up hw leaf
  janus64_run until [$head]
  all_goals
    simp [saved,setRegF,W.prfAddr,Args.forW,Nat.add_assoc,ha,ht,hl,hk,leaf,
      Nat.mod_eq_of_lt bl,Nat.mod_eq_of_lt bk,Nat.mod_eq_of_lt bt,
      Nat.mod_eq_of_lt (by omega : i < 4294967296), Nat.mod_eq_of_lt (show z.kp<18446744073709551616 by omega)]
    repeat' apply And.intro
    all_goals bv_omega))

theorem launch16 : Launch c16 0x2199c4 := by sc_launch c16 until 0x21acf0
theorem launch24 : Launch c24 0x21d48b := by sc_launch c24 until 0x21e2a0
theorem launch32 : Launch c32 0x220dad := by sc_launch c32 until 0x221bd0

end SignChain
end HarnessX86.Process
