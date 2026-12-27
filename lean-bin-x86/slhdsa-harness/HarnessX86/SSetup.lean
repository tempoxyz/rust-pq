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

def mark (v : S) (z : Args) (m : Memory) (i : Nat) :=
  if v.n=24 then m.writeLE (z.sp+v.stash) 8 i else m

def setup (v : S) (z : Args) (m : Memory) (i x : Nat) :=
  let a := z.sp+v.tmp
  let m := mark v z m i
  let m := (m.writeLE (a+8) 4 0).writeLE a 8 z.tree
  let m := (m.writeLE (a+12) 4 6).writeLE (a+16) 4 z.kp
  let m := (m.writeLE (a+20) 4 0).writeLE (a+24) 4 x
  m.writeLE (z.sp-8) 8 v.secret.pc

def Setup (v : S) : Prop :=
  ∀ (z : Args) (s : State) (i x ptr len : Nat), s.rip = BitVec.ofNat 64 v.idx →
    Row v z s i ptr len → s.regs 0 = BitVec.ofNat 64 x →
    8 ≤ z.sp → z.sp+v.save ≤ 2^47 → x < 2^32 → i < 35 → z.kp < 2^32 → z.tree < 2^64 →
    s.mem.accessible (z.sp-8) (8+v.save) true →
    s.mem.readLE (z.sp+v.tree) 8 = z.tree → s.mem.readLE (z.sp+v.leaf) 4 = z.kp →
    s.mem.readLE (z.sp+v.zero) 4 = 0 →
    ReachesRet image (BitVec.ofNat 64 v.node.one.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+v.dest) ∧
      t.regs 6 = BitVec.ofNat 64 (z.sp+v.pk) ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+v.tmp) ∧
      t.regs 1 = BitVec.ofNat 64 (z.sp+v.sk) ∧ t.regs 3 = BitVec.ofNat 64 len ∧
      t.regs v.secret.pr = BitVec.ofNat 64 ptr ∧ Track v z t ∧ Tag v t i ∧
      t.mem = setup v z s.mem i x

macro "sf_setup " v:term " until " pc0:num : tactic => `(tactic| (
  rintro z s i x ptr len pc ⟨⟨h4,h3,pr,h15,h13⟩,h2⟩ h0 lo hi bx ii bk bt hw ht hk hz
  simp only [$v:term] at hi hw ht hk hz pr h13
  janus64_run until [$pc0]
  all_goals
    simp [setup,mark,S.tmp,S.dest,Track,Tag,setRegF,h3,h15,h13,h4,h2,pr,Nat.add_assoc,
      Nat.mod_eq_of_lt (show x < 4294967296 from bx),
      Nat.mod_eq_of_lt (show z.kp < 4294967296 from bk),Nat.mod_eq_of_lt bt]
    repeat' apply And.intro
    all_goals bv_omega))

theorem setup16 : Setup s16 := by sf_setup s16 until 0x21acf0
theorem setup24 : Setup s24 := by sf_setup s24 until 0x21e2a0
theorem setup32 : Setup s32 := by sf_setup s32 until 0x221bd0

end SignF
end HarnessX86.Process
