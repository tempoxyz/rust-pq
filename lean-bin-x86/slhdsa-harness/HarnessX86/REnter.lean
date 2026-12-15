import HarnessX86.RConfig
import HarnessX86.Spill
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

abbrev R.vec (r : R) := r.bb-24
abbrev pushes := [3,12,13,14,15,5]

structure In (r : R) (s : State) (z : Args) (a : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 (z.sp+r.frame-8)
  dst : s.regs 7 = BitVec.ofNat 64 z.d
  height : (s.regs 6).toNat % 2^32 = z.hp
  leaf : (s.regs 2).toNat % 2^32 = z.kp
  sig : s.regs 1 = BitVec.ofNat 64 z.sig
  len : s.regs 8 = BitVec.ofNat 64 (r.sigLen z.hp)
  msg : s.regs 9 = BitVec.ofNat 64 a
  seed : s.mem.readLE (z.sp+r.frame) 8 = z.seed
  tree : s.mem.readLE (z.sp+r.frame+8) 8 = z.tree
  layer : s.mem.readLE (z.sp+r.frame+16) 4 = z.layer

def preMem (r : R) (s : State) (z : Args) :=
  let m := spill s (z.sp+r.acc+208) pushes
  let m := m.writeLE (z.sp+r.len) 8 (r.sigLen z.hp)
  let m := if r.n=24 then m.writeLE (z.sp+48) 8 z.sig else m
  let m := (m.writeLE (z.sp+r.ht) 4 z.hp).writeLE (z.sp+r.d) 8 z.d
  m.writeLE (z.sp-8) 8 r.digit

structure Early (r : R) (z : Args) (s : State) : Prop where
  layer : s.regs 3 = BitVec.ofNat 64 z.layer
  tree : s.regs (if r.n=24 then 14 else 12) = BitVec.ofNat 64 z.tree
  seed : s.regs r.seedR = BitVec.ofNat 64 z.seed
  sig : r.n ≠ 24 → s.regs 14 = BitVec.ofNat 64 z.sig
  idx : s.regs 5 = BitVec.ofNat 64 z.kp

theorem Early.pass (h : Early r z s) (k : saved s t) (hr : r.seedR=12 ∨ r.seedR=15) :
    Early r z t := by
  refine ⟨k.r3.trans h.layer,?_,?_,fun n => k.r14.trans (h.sig n),k.r5.trans h.idx⟩
  · rw [← h.tree];split
    · exact k.r14
    · exact k.r12
  · rw [← h.seed];rcases hr with h|h
    · rw [h,k.r12]
    · rw [h,k.r15]

def Enter (r : R) : Prop :=
  ∀ (s : State) (z : Args) (a : Nat), s.rip = BitVec.ofNat 64 r.pc → In r s z a →
    bssEnd+1024 ≤ z.sp → z.sp+r.frame+20 ≤ 2^47 → z.d < 2^47 → z.sig < 2^47 →
    z.layer < 2^32 → z.kp < 2^32 → r.sigLen z.hp < 2^47 →
    s.mem.accessible (z.sp-8) (8+r.frame+20) true →
    ReachesRet image (BitVec.ofNat 64 r.dig.pc) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+r.vec) ∧
      t.regs 6 = BitVec.ofNat 64 a ∧ Early r z t ∧ t.mem = preMem r s z

macro "rec_entry " v:term " to " pc:num : tactic => `(tactic| (
  rintro s z a hp ⟨h4,h7,h6,h2,h1,h8,h9,hk,ht,hl⟩ lo hi hd hs ly kp sl hw
  simp only [R.frame,$v:term,Nat.add_assoc,Nat.reduceAdd] at h4 hk ht hl hi hw
  have stack : s.regs 4 = BitVec.ofNat 64 (z.sp+(($v:term).acc+256)) := by rw [h4] <;> dsimp only [$v:term] <;> bv_omega
  clear h4
  janus64_run until [$pc]
  refine ⟨by bv_omega,?_,?_,?_⟩
  · dsimp only [R.vec,$v:term];bv_omega
  · constructor <;> simp [setRegF,$v:term] <;> bv_omega
  · simp only [Nat.reducePow] at h6
    rw [h6];rfl))

theorem entry16 : Enter v16 := by rec_entry v16 to 0x2097d0
theorem entry24 : Enter v24 := by rec_entry v24 to 0x20fb70
theorem entry32 : Enter v32 := by rec_entry v32 to 0x216250

end Recovery
end HarnessX86.Process
