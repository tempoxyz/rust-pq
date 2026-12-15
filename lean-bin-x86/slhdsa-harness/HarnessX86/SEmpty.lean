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

def header (v : S) (z : Args) (m : Memory) :=
  let sp := z.sp
  let m := m.writeLE (sp+v.dp) 8 z.ptr
  let m := (m.writeLE (sp+v.vec) 8 0).writeLE (sp+v.vec+8) 8 1
  let m := (m.writeLE (sp+v.vec+16) 8 0).writeLE (sp+v.leaf) 4 z.kp
  (m.writeLE (sp+v.tree) 8 z.tree).writeLE (sp+v.zero) 4 0

def Start (v : S) : Prop :=
  ∀ (z : Args) (s : State), s.rip = BitVec.ofNat 64 v.b.done → s.regs 4 = BitVec.ofNat 64 z.sp →
    s.regs 15 = BitVec.ofNat 64 z.tree → (v.n≠16 → s.regs 13 = BitVec.ofNat 64 z.a) →
    0 < z.a → z.a ≤ 14 → z.ptr < 2^47 → z.kp < 2^32 → z.tree < 2^64 →
    z.sp+v.save ≤ 2^47 → s.mem.accessible z.sp v.save true →
    s.mem.readLE (z.sp+v.tmp+8) 8 = z.ptr → s.mem.readLE (z.sp+v.ad2) 8 = z.tree →
    s.mem.readLE (z.sp+v.ad2+8) 4 = 0 → s.mem.readLE (z.sp+v.ad2+16) 4 = z.kp →
    s.mem.readLE (z.sp+v.a) 4 = z.a →
    ReachesRet image (BitVec.ofNat 64 v.row) s fun t =>
      Row v z t 0 1 0 ∧ t.mem = header v z s.mem

macro "sf_start " v:term " to " hd:num bad:num : tactic => `(tactic| (
  intro z s pc h4 ht hw az al bp bk bt hi wr rd tr ly kp ha
  simp [S.tmp,$v:term,Nat.add_assoc] at hw hi wr rd tr ly kp ha
  janus64_run until [$hd,$bad]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals first | omega | (simp [Row,Regs,Track,setRegF,h4,ht,hw,header,S.vec,Nat.add_assoc,
    Nat.mod_eq_of_lt (show z.kp<4294967296 from bk),Nat.mod_eq_of_lt bt,
    Nat.mod_eq_of_lt (show z.ptr<18446744073709551616 by omega)] <;> bv_omega)))

theorem start16 : Start s16 := by sf_start s16 to 0x21a15e 0x21a055
theorem start24 : Start s24 := by sf_start s24 to 0x21dcfe 0x21dbd3
theorem start32 : Start s32 := by sf_start s32 to 0x22163e 0x221507

end SignF
end HarnessX86.Process
