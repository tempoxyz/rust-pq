import HarnessX86.MHFront
import HarnessX86.DRSites6
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 850000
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

def ivRegs (s : State) (v : List Spec.SHA256.Word) :=
  s.regs 11=BitVec.setWidth 64 v[0]! ∧
  s.regs 9=BitVec.setWidth 64 v[1]! ∧
  s.regs 6=BitVec.setWidth 64 v[2]! ∧
  s.regs 7=BitVec.setWidth 64 v[3]! ∧
  s.regs 2=BitVec.setWidth 64 v[4]! ∧
  s.regs 8=BitVec.setWidth 64 v[5]! ∧
  s.regs 1=BitVec.setWidth 64 v[6]! ∧
  s.regs 0=BitVec.setWidth 64 v[7]!

theorem feedAdd (s : State) (v : W32.Vector) (pc : s.rip=0x2084d9#64)
    (g : mirrors rd208440 s) (cur : W32.inRegs rd208440 s v) :
    ReachesRet image 0x20850b s fun t =>
      t.regs 4=s.regs 4 ∧ stable rd208440.live s t ∧ t.mem=s.mem ∧
      ivRegs t (W32.feed Spec.SHA256.H0 v) := by
  rcases v with ⟨a,b,c,d,e,f,g',h⟩
  simp only [W32.inRegs,rd208440] at cur
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := cur
  have r9 := (g 9 14 (by decide)).trans rb
  have r8 := (g 8 12 (by decide)).trans rf
  janus64_run until [0x20850b]
  all_goals
    rw [Seed.feed_iv]
    simp [ivRegs,stable,rd208440,setRegF,BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64)]

theorem feedStore (s : State) (sp : Nat) (v : List Spec.SHA256.Word)
    (pc : s.rip=0x20850b#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hs : sp+64≤2^47) (hw : s.mem.accessible (sp+32) 32 true) (r : ivRegs s v) :
    ReachesRet image 0x20852e s fun t =>
      t.regs=s.regs ∧ t.mem=W32.writeState s.mem (sp+32) v := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := r
  janus64_run until [0x20852e]
  all_goals first | rfl | (simp [W32.writeState,Seed.trim32,Nat.add_assoc] <;> rfl)

theorem feed (s : State) (sp : Nat) (v : W32.Vector) (pc : s.rip=0x2084d9#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (hs : sp+64≤2^47) (hw : s.mem.accessible (sp+32) 32 true)
    (g : mirrors rd208440 s) (cur : W32.inRegs rd208440 s v) :
    ReachesRet image 0x20852e s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable rd208440.live s t ∧
      t.mem=W32.writeState s.mem (sp+32) (W32.feed Spec.SHA256.H0 v) := by
  refine chain (feedAdd s v pc g cur) ?_
  rintro u up ⟨u4,k,mu,r⟩
  refine (feedStore u sp _ up (u4.trans h4) hs (by rw [mu];exact hw) r).mono ?_
  rintro a ⟨ga,ma⟩
  rw [ga,ma,mu]
  exact ⟨u4.trans h4,by unfold stable;rw [ga];exact k,rfl⟩

theorem launch16 (s : State) (z : Args) (pc : s.rip=0x20852e#64)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (h5 : s.regs 5=BitVec.ofNat 64 z.pm)
    (h13 : s.regs 13=BitVec.ofNat 64 z.len) (h15 : s.regs 15=32#64)
    (cut : 16≤z.len) (lo : 8≤z.sp) (hi : z.sp+464≤2^47) (hw : s.mem.accessible (z.sp-8) 8 true) :
    ReachesRet image 0x20b810 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+376) ∧
      t.regs 6=BitVec.ofNat 64 (z.sp+32) ∧ t.regs 2=64#64 ∧ t.regs 1=BitVec.ofNat 64 (z.pm+16) ∧
      t.regs 8=BitVec.ofNat 64 (z.len-16) ∧ t.mem=s.mem.writeLE (z.sp-8) 8 0x208553 ∧
      t.regs 15=32#64 := by
  janus64_run until [0x20b810]
  all_goals try simp [setRegF,h15]
  all_goals repeat' apply And.intro
  all_goals first | rfl | bv_omega


end Sha.Message
end HarnessX86.Process
