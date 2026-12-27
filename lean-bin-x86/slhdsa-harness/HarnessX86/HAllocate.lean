import HarnessX86.HConfig
import HarnessX86.Shared
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}

open Arena
abbrev H.alloc (z : H) := z.pc+0x24f
abbrev H.afterSet (z : H) := z.pc+0x29a
abbrev H.afterCopy (z : H) := z.pc+0x2cc
abbrev H.afterFinish (z : H) := z.pc+0x2da

def Allocate (z : H) : Prop :=
  ∀ (s : State) (sp n off : Nat), s.rip = BitVec.ofNat 64 z.alloc → s.regs 4 = BitVec.ofNat 64 sp →
    bssEnd+296 ≤ sp → sp+504 ≤ 2^47 → s.mem.accessible (sp-8) 512 true →
    s.mem.readLE (sp+8) 8 = n → 0 < n → off+n ≤ limit → s.mem.readLE cursor 8 = off →
    s.mem.accessible cursor 8 true → HasSet s.mem →
    ReachesRet image 0x205a10 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (Arena.base+off) ∧
      t.regs 6 = 0 ∧ t.regs 2 = BitVec.ofNat 64 n ∧
      t.regs 3 = BitVec.ofNat 64 n ∧ t.regs 14 = BitVec.ofNat 64 (Arena.base+off) ∧
      t.mem = (s.mem.writeLE cursor 8 (off+n)).writeLE (sp-8) 8 z.afterSet

def header (m : Memory) (d p n : Nat) :=
  ((m.writeLE d 8 n).writeLE (d+8) 8 p).writeLE (d+16) 8 n

def Clone (z : H) : Prop :=
  ∀ (s : State) (sp n d p : Nat), s.rip = BitVec.ofNat 64 z.afterSet → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 3 = BitVec.ofNat 64 n → s.regs 14 = BitVec.ofNat 64 p →
    bssEnd+296 ≤ sp → sp+504 ≤ d → d+24 ≤ 2^47 → p < 2^47 → n < 2^47 →
    s.mem.accessible (sp-8) 512 true → s.mem.accessible d 24 true → s.mem.readLE sp 8 = d →
    HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+232) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+16) ∧ t.regs 2 = 208 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = BitVec.ofNat 64 (sp+232) ∧
      t.mem = (header s.mem d p n).writeLE (sp-8) 8 z.afterCopy

def CallFinish (z : H) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 z.afterCopy → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp+504 ≤ 2^47 → s.mem.accessible (sp-8) 8 true →
    ReachesRet image 0x21a930 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = s.regs 15 ∧ t.regs 6 = s.regs 14 ∧
      t.regs 2 = s.regs 3 ∧ t.mem = s.mem.writeLE (sp-8) 8 z.afterFinish

macro "h_alloc " negpc:num " or " empty:num " or " fail:num " or " bad:num : tactic => `(tactic| (
  rintro s sp n off pc h4 lo up hw hn np hn0 he hc ⟨ha,hp⟩
  simp only [limit,cursor,bssEnd,inputBase,inputSize] at lo hn0 he hc
  janus64_run until [0x205a10,$negpc,$empty,$fail,$bad]
  all_goals first | (simp only [BitVec.msb_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat] at *; omega) | (unfold Arena.base;repeat' first | apply And.intro | bv_omega)))

macro "h_clone" : tactic => `(tactic| (
  rintro s sp n d p pc h4 h3 h14 lo away up hp hn hw hd ha ⟨ht,hg⟩
  simp only [bssEnd,inputBase,inputSize] at lo
  janus64_run until [0x205990]
  all_goals repeat' first | apply And.intro | rfl | bv_omega))

macro "h_call" : tactic => `(tactic| (
  intro s sp pc h4 lo up hw
  janus64_run until [0x21a930]
  all_goals repeat' first | apply And.intro | rfl | bv_omega))

theorem alloc16 : Allocate h16 := by h_alloc 0x21acd6 or 0x21ac7c or 0x21ace0 or 0x21acdb
theorem clone16 : Clone h16 := by h_clone
theorem call16 : CallFinish h16 := by h_call

theorem alloc24 : Allocate h24 := by h_alloc 0x21e286 or 0x21e22c or 0x21e290 or 0x21e28b
theorem clone24 : Clone h24 := by h_clone
theorem call24 : CallFinish h24 := by h_call

theorem alloc32 : Allocate h32 := by h_alloc 0x221bb6 or 0x221b5c or 0x221bc0 or 0x221bbb
theorem clone32 : Clone h32 := by h_clone
theorem call32 : CallFinish h32 := by h_call

end HMsg
end HarnessX86.Process
