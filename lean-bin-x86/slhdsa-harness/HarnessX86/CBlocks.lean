import HarnessX86.CConfig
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

def Clear (r : C) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.body → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+r.aa+208 ≤ 2^47 → s.mem.accessible (sp+r.aa) 208 true →
    ReachesRet image (BitVec.ofNat 64 r.first.head) s fun t =>
      Stream.Keep r.ix s t ∧ t.regs 0 = 0 ∧ t.regs r.ix = 0 ∧ t.mem = zeroBlocks s.mem (sp+r.aa) 13

def Write (r : C) : Prop :=
  ∀ (s : State) (z : Args) (i j d : Nat),
    s.rip = BitVec.ofNat 64 r.first.done → s.regs 4 = BitVec.ofNat 64 z.sp →
    s.regs r.jr = BitVec.ofNat 64 j → s.regs r.ir = BitVec.ofNat 64 (i*2^24) →
    i < 256 → j < 15 → z.sp+r.bb+32 ≤ 2^47 → s.mem.accessible z.sp (r.bb+32) true →
    Fields r z s.mem d →
    ReachesRet image (BitVec.ofNat 64 r.second.head) s fun t =>
      Stream.Keep r.ix s t ∧ t.regs 0 = s.regs 0 ∧ t.regs r.ix = 0 ∧
      t.mem = W.addrWords s.mem (z.sp+r.bb) z.forW i j

macro "sc_keep" : tactic => `(tactic| (
  intro w h n
  simp [Stream.live] at h
  simp [setRegF,n,show w≠0 by omega,show w≠1 by omega,show w≠2 by omega]))

macro "sc_clear " v:term " to " hd:num : tactic => `(tactic| (
  intro s sp pc h4 hal hv hw
  simp only [$v:term,Nat.reduceAdd,Nat.add_assoc] at hv hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$hd]
  refine ⟨?_,rfl⟩
  sc_keep))

macro "sc_addr " v:term " to " hd:num : tactic => `(tactic| (
  rintro s z i j d pc h4 hjr hir hi hj hv hw ⟨hl,ht,hk,_⟩
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at hl ht hk hv hw hjr hir
  have hb : revBytesNat 4 j < 2^32 := rev_bound _ _
  have hly : revBytesNat 4 z.layer < 2^32 := rev_bound _ _
  have hkp : revBytesNat 4 z.kp < 2^32 := rev_bound _ _
  janus64_run until [$hd]
  refine ⟨by sc_keep,?_⟩
  rw [Nat.mod_eq_of_lt hly,Nat.mod_eq_of_lt hkp,
      Nat.mod_eq_of_lt (by omega : i*16777216 < 4294967296),
      Nat.mod_eq_of_lt (by omega : j < 4294967296),Nat.mod_eq_of_lt hb]
  all_goals rfl))

theorem clear16 : Clear c16 := by sc_clear c16 to 0x219af9
theorem addr16 : Write c16 := by sc_addr c16 to 0x219bc9
theorem clear24 : Clear c24 := by sc_clear c24 to 0x21d5d9
theorem addr24 : Write c24 := by sc_addr c24 to 0x21d6a9
theorem clear32 : Clear c32 := by sc_clear c32 to 0x220ef9
theorem addr32 : Write c32 := by sc_addr c32 to 0x220fc9

end SignChain
end HarnessX86.Process
