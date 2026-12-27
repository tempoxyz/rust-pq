import HarnessX86.RSpace
import HarnessX86.WAddr
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def Args.forW (z : Args) : W.Args := ⟨z.sp,z.seed,0,z.d,z.layer,z.tree,z.kp⟩

structure Constants (r : R) (z : Args) (m : Memory) : Prop where
  layer : m.readLE (z.sp+r.be+4) 4 = revBytesNat 4 z.layer
  tree : m.readLE (z.sp+r.treeBE) 8 = revBytesNat 8 z.tree
  node : m.readLE (z.sp+r.be) 4 = revBytesNat 4 z.kp

structure Fields (r : R) (z : Args) (m : Memory) (i : Nat) : Prop extends Constants r z m where
  chain : m.readLE (z.sp+r.be+8) 4 = i*2^24

def Clear (r : R) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.body → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+r.aa+208 ≤ 2^47 → s.mem.accessible (sp+r.aa) 208 true →
    ReachesRet image (BitVec.ofNat 64 r.one.head) s fun t =>
      stable s t ∧ t.regs 0 = 0 ∧ t.regs 5 = 0 ∧ t.mem = zeroBlocks s.mem (sp+r.aa) 13

def Serialize (r : R) : Prop :=
  ∀ (s : State) (z : Args) (i j : Nat),
    s.rip = BitVec.ofNat 64 r.one.done → s.regs 4 = BitVec.ofNat 64 z.sp →
    s.regs r.jr = BitVec.ofNat 64 j → i < 256 → j < 15 →
    z.sp+r.bb+32 ≤ 2^47 → s.mem.accessible z.sp (r.bb+32) true → Fields r z s.mem i →
    ReachesRet image (BitVec.ofNat 64 r.two.head) s fun t =>
      stable s t ∧ t.regs 0 = s.regs 0 ∧ t.regs 5 = 0 ∧
      t.mem = W.addrWords s.mem (z.sp+r.bb) z.forW i j

macro "r_clear " hd:num : tactic => `(tactic| (
  intro s sp pc h4 hal hv hw
  simp only [Nat.reduceAdd,Nat.add_assoc] at hv hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$hd]
  exact ⟨by simp [stable,setRegF],rfl⟩))

macro "r_emit " hd:num : tactic => `(tactic| (
  rintro s z i j pc h4 hjr hi hj hv hw ⟨⟨hl,ht,hk⟩,hx⟩
  simp only [Nat.add_assoc,Nat.reduceAdd] at hl ht hk hx hv hw
  have hb : revBytesNat 4 j < 2^32 := rev_bound _ _
  have hly : revBytesNat 4 z.layer < 2^32 := rev_bound _ _
  have hkp : revBytesNat 4 z.kp < 2^32 := rev_bound _ _
  janus64_run until [$hd]
  refine ⟨by simp [stable,setRegF],?_⟩
  rw [Nat.mod_eq_of_lt hly,Nat.mod_eq_of_lt hkp,
      Nat.mod_eq_of_lt (by omega : i*16777216 < 4294967296),
      Nat.mod_eq_of_lt (by omega : j < 4294967296),Nat.mod_eq_of_lt hb]
  all_goals rfl))

theorem clear16 : Clear v16 := by r_clear 0x21bd29
theorem addr16 : Serialize v16 := by r_emit 0x21bde9

theorem clear24 : Clear v24 := by r_clear 0x21f4e9
theorem addr24 : Serialize v24 := by r_emit 0x21f5b9

theorem clear32 : Clear v32 := by r_clear 0x222d99
theorem addr32 : Serialize v32 := by r_emit 0x222e69

end Recovery
end HarnessX86.Process
