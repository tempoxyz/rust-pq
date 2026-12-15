import HarnessX86.MHRoot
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

def msgKept (q : Config) (z : Args) (t : State) (ptr : Nat) :=
  outerRegs q z t ∧ t.regs 13=BitVec.ofNat 64 z.len ∧
    (if q.wide then t.regs 3=BitVec.ofNat 64 ptr ∧ t.regs 5=BitVec.ofNat 64 (3*q.n) ∧
      t.regs 14=BitVec.ofNat 64 z.d else t.regs 14=BitVec.ofNat 64 ptr ∧ t.regs 3=BitVec.ofNat 64 (3*q.n))

theorem msgKept.pass (h : msgKept q z s ptr) (g : saved s t) : msgKept q z t ptr := by
  refine ⟨h.1.pass g,g.r13.trans h.2.1,?_⟩
  have j := h.2.2
  cases c : q.wide <;> simp only [c,Bool.false_eq_true,ite_false,ite_true] at j ⊢
  · exact ⟨g.r14.trans j.1,g.r3.trans j.2⟩
  · exact ⟨g.r3.trans j.1,g.r5.trans j.2.1,g.r14.trans j.2.2⟩

def Copy (q : Config) :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 q.cp →
    s.regs 4=BitVec.ofNat 64 z.sp → holding q z s → loaded q s ptr →
    8≤z.sp → z.sp≤2^47 → s.mem.accessible (z.sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      msgKept q z t ptr ∧ Scratch.memCall t z.sp (ptr+3*q.n) z.pm z.len ∧
      t.mem=s.mem.writeLE (z.sp-8) 8 q.cpRet

local macro "mh_msg " q:term : tactic => `(tactic| (
  rintro s z ptr pc h4 ⟨⟨h5,h13,h12,h15⟩,d⟩ src lo hi hw ⟨got,cp⟩
  simp [$q:term,Config.wide,loaded] at pc h12 h15 src d
  obtain ⟨r1,r2⟩ := src
  janus64_run until [0x205990]
  all_goals
    simp [msgKept,outerRegs,Scratch.memCall,$q:term,Config.wide,setRegF,h5,h12,h15,h13,r1,r2,d]
    all_goals repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem msg16 : Copy c16 := by mh_msg c16
theorem msg24 : Copy c24 := by mh_msg c24
theorem msg32 : Copy c32 := by mh_msg c32

def carried (q : Config) (z : Args) (s : State) :=
  outerRegs q z s ∧ (q.wide=true → s.regs 14=BitVec.ofNat 64 z.d)

theorem carried.pass (r : carried q z s) (g : saved s t) : carried q z t :=
  ⟨r.1.pass g,fun h => g.r14.trans (r.2 h)⟩

def Invoke (q : Config) :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 q.cpRet →
    s.regs 4=BitVec.ofNat 64 z.sp → msgKept q z s ptr →
    8≤z.sp → z.sp+q.frame≤2^47 → s.mem.accessible (z.sp-8) 8 true →
    ReachesRet image (BitVec.ofNat 64 (Stream.entry q.wide)) s fun t =>
      carried q z t ∧ Stream.Invoke q.wide s t z.sp (z.sp+q.dig) ptr (3*q.n+z.len) q.raw

local macro "mh_iv " q:term " to " target:term : tactic => `(tactic| (
  rintro s z ptr pc h4 ⟨⟨h12,h15⟩,h13,k⟩ lo hi hw
  simp [$q:term,Config.wide,Stream.entry] at pc h12 h15 hi k ⊢
  rcases k with ⟨v1,v2⟩
  try obtain ⟨r5,r14⟩ := v2
  janus64_run until [$target]
  all_goals
    simp [carried,outerRegs,Stream.Invoke,Stream.entry,Stream.iv,$q:term,Config.wide,setRegF,h12,h15,h13]
    all_goals repeat' apply And.intro
    all_goals try first | rfl | assumption | bv_omega))

theorem iv16 : Invoke c16 := by mh_iv c16 to 0x20b810
theorem iv24 : Invoke c24 := by mh_iv c24 to 0x211be0
theorem iv32 : Invoke c32 := by mh_iv c32 to 0x211be0

theorem shortCode (h : Real q) : Copy q ∧ Invoke q := by
  rcases h with rfl|rfl|rfl
  · exact ⟨msg16,iv16⟩
  · exact ⟨msg24,iv24⟩
  · exact ⟨msg32,iv32⟩


end Sha.Message
end HarnessX86.Process
