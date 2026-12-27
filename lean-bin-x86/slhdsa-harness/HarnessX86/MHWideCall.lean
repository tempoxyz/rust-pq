import HarnessX86.MHWide
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def Compress (q : Config) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 q.long → s.regs 4=BitVec.ofNat 64 z.sp →
    armed q z true s → s.mem.readLE (z.sp+32) 8=z.rt →
    8≤z.sp → z.sp+368≤2^47 → z.sp%16=0 → s.mem.accessible (z.sp-8) 376 true →
    z.a+q.n≤2^47 → s.mem.accessible z.a q.n false → (z.a+q.n≤z.sp ∨ z.sp+368≤z.a) →
    z.pub+q.n≤2^47 → s.mem.accessible z.pub q.n false → (z.pub+q.n≤z.sp ∨ z.sp+368≤z.pub) →
    z.rt+q.n≤2^47 → s.mem.accessible z.rt q.n false → (z.rt+q.n≤z.sp ∨ z.sp+368≤z.rt) →
    z.pm+q.cut≤2^47 → s.mem.accessible z.pm q.cut false → (z.pm+q.cut≤z.sp ∨ z.sp+368≤z.pm) →
    ReachesRet image 0x211600 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+248) ∧
      t.regs 6=0x200348#64 ∧ t.regs 2=BitVec.ofNat 64 (z.sp+48) ∧ t.regs 1=128#64 ∧
      t.regs 8=0#64 ∧ t.regs 3=BitVec.ofNat 64 (z.sp+248) ∧ keep q z t ∧
      t.mem=(pack q s.mem z).writeLE (z.sp-8) 8 (wback q)

local macro "mh_block " q:term : tactic => `(tactic| (
  rintro s z pc h4 ⟨⟨h3,h14,h5,h13⟩,rr⟩ rt lo hi al hw ha ra na hb rb nb hc rc nc hd rd nd
  obtain ⟨h12,h15⟩ := rr rfl
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp [$q:term] at pc ha ra na hb rb nb hc rc nc hd rd nd h12 h15
  janus64_run [al,align] until [0x211600]
  all_goals
    simp [keep,outerRegs,pack,wback,$q:term,setRegF,h5,h13,h12,h15]
    all_goals repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem compress24 : Compress c24 := by mh_block c24
theorem compress32 : Compress c32 := by mh_block c32

def PostW (q : Config) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 (wback q) → s.regs 4=BitVec.ofNat 64 z.sp →
    s.regs 3=BitVec.ofNat 64 (z.sp+248) → keep q z s → q.cut≤z.len → z.len≤1048580 →
    8≤z.sp → z.sp+368≤2^47 → s.mem.accessible (z.sp-8) 8 true →
    ReachesRet image 0x211be0 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+184) ∧
      t.regs 6=BitVec.ofNat 64 (z.sp+248) ∧ t.regs 2=128#64 ∧
      t.regs 1=BitVec.ofNat 64 (z.pm+q.cut) ∧ t.regs 8=BitVec.ofNat 64 (z.len-q.cut) ∧
      t.mem=s.mem.writeLE (z.sp-8) 8 q.back ∧ outerRegs q z t

local macro "mh_rest " q:term : tactic => `(tactic| (
  rintro s z pc h4 h3 ⟨h5,h13,h12,h15⟩ cut max lo hi hw
  simp [$q:term,wback] at pc cut h12 h15
  janus64_run until [0x211be0]
  all_goals
    simp [outerRegs,$q:term,setRegF,h12,h15]
    all_goals repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem post24 : PostW c24 := by mh_rest c24
theorem post32 : PostW c32 := by mh_rest c32

theorem wideCode (w : Wide q) : Compress q ∧ PostW q := by
  rcases w with rfl|rfl;exact ⟨compress24,post24⟩;exact ⟨compress32,post32⟩


end Sha.Message
end HarnessX86.Process
