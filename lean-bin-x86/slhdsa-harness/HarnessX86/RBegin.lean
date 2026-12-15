import HarnessX86.RAddress
import HarnessX86.RAddr
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

def hoist (r : R) (z : Args) (m : Memory) (ptr : Nat) :=
  let m := (m.writeLE (z.sp+r.dlen) 8 r.count).writeLE (z.sp+r.dp) 8 ptr
  let m := (m.writeLE (z.sp+r.treeBE) 8 (revBytesNat 8 z.tree)).writeLE (z.sp+r.be+4) 4 (revBytesNat 4 z.layer)
  let m := m.writeLE (z.sp+r.be) 4 (revBytesNat 4 z.kp)
  m.writeLE (z.sp+r.safe) 8 (r.count+z.hp)

def Begin (r : R) : Prop :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip = BitVec.ofNat 64 r.seeded →
    s.regs 4 = BitVec.ofNat 64 z.sp → Early r z s → z.hp ≤ 9 → ptr < 2^47 →
    z.sp+r.frame+20 ≤ 2^47 → s.mem.accessible z.sp (r.frame+20) true →
    z.tree < 2^64 → z.layer < 2^32 → z.kp < 2^32 → Book r z s.mem → Pts r z s.mem → s.mem.readLE (z.sp+r.kp) 4 = z.kp →
    s.mem.readLE (z.sp+r.vec+8) 8 = ptr → s.mem.readLE (z.sp+r.vec+16) 8 = r.count →
    ReachesRet image (BitVec.ofNat 64 r.head) s fun t =>
      Core r z t 0 ∧ (r.n=16 → t.regs 1 = 0) ∧ (r.n=24 → t.regs 2 = BitVec.ofNat 64 (r.count+z.hp)) ∧
        (r.n=32 → t.regs 2 = 0 ∧ t.regs 1 = BitVec.ofNat 64 (r.count+z.hp)) ∧
        t.mem = hoist r z s.mem ptr

theorem chunks24 (k : Nat) (h : k ≤ 9) :
    (51+k)*24*12297829382473034411/18446744073709551616 = (51+k)*16 := by
  have eq : (51+k)*24*12297829382473034411 = (51+k)*16*18446744073709551616 + (51+k)*8 := by omega
  rw [eq,Nat.mul_comm ((51+k)*16),Nat.mul_add_div (by decide : 18446744073709551616 > 0) _ _,Nat.div_eq_of_lt (by omega : (51+k)*8 < 18446744073709551616)] <;> omega

macro "r_begin " v:term " to " pc:num bad:num : tactic => `(tactic| (
  rintro s z q hp h4 ⟨_,_,hk,hs,_⟩ hh hq hi hw tr ly kp ⟨_,_,hl,_⟩ ⟨ht,hy⟩ hx hptr hlen
  simp only [$v:term,R.frame,R.vec,R.count,R.sigLen,Nat.reduceSub,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd]
    at hk hs hi hw hl ht hy hx hptr hlen
  janus64_run until [$pc,$bad]

  refine ⟨⟨h4,by simp [setRegF,$v:term] <;> bv_omega,by simp [setRegF,$v:term] <;> bv_omega,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simp [setRegF,$v:term,hk,hs,hoist,R.count]
  all_goals try apply BitVec.eq_of_toNat_eq
  all_goals
    have a : revBytesNat 4 z.layer < 4294967296 := rev_bound _ _
    have b : revBytesNat 4 z.kp < 4294967296 := rev_bound _ _
    simp only [Nat.mod_eq_of_lt (show z.tree < 18446744073709551616 from tr),
        Nat.mod_eq_of_lt (show z.layer < 4294967296 from ly), Nat.mod_eq_of_lt (show z.kp < 4294967296 from kp),
        Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    try rw [chunks24 _ hh]
    try apply congrArg
    omega))

theorem begin16 : Begin v16 := by r_begin v16 to 0x21bc43 0x21bfd7
theorem begin24 : Begin v24 := by r_begin v24 to 0x21f3d3 0x21f81b
theorem begin32 : Begin v32 := by r_begin v32 to 0x222c78 0x2230cb

end Recovery
end HarnessX86.Process
