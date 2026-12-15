import HarnessX86.LConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

structure In (r : Shape) (s : State) (z : Args) (a : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 (z.sp+r.frame-8)
  dst : s.regs 7 = BitVec.ofNat 64 z.d
  height : (s.regs 6).toNat % 2^32 = z.hp
  leaf : (s.regs 2).toNat % 2^32 = z.kp
  sig : s.regs 1 = BitVec.ofNat 64 z.sig
  len : s.regs 8 = BitVec.ofNat 64 (r.sigLen z)
  msg : s.regs 9 = BitVec.ofNat 64 a
  seed : s.mem.readLE (z.sp+r.frame) 8 = z.seed
  tree : s.mem.readLE (z.sp+r.frame+8) 8 = z.tree
  layer : s.mem.readLE (z.sp+r.frame+16) 4 = z.layer

def preMem (r : Shape) (s : State) (z : Args) :=
  let m := spill s (z.sp+r.slot) Recovery.pushes
  let m := m.writeLE (z.sp+(r.slot-4096)) 8 0
  let m := (m.writeLE (z.sp+r.ht) 4 z.hp).writeLE (z.sp+r.dst) 8 z.d
  m.writeLE (z.sp-8) 8 r.digit

def early (r : Shape) (z : Args) (s : State) :=
  s.regs r.sr=BitVec.ofNat 64 z.sig ∧ s.regs r.kr=BitVec.ofNat 64 z.kp ∧
  s.regs r.br=BitVec.ofNat 64 z.tree ∧
  s.regs (if r.n=16 then 13 else if r.n=24 then 5 else 3)=BitVec.ofNat 64 (r.sigLen z) ∧
  (r.n≠24 → s.regs 5=BitVec.ofNat 64 z.layer)

theorem early.pass (h : Real r) (e : early r z s) (g : saved s t) : early r z t := by
  rcases h with rfl|rfl|rfl <;>
    simp [early,Shape.n,l16,l24,l32,Keys.Variant.n,Keys.q16,Keys.q24,Keys.q32,
      Portable.b16,Portable.b24,Portable.b32,g.r3,g.r5,g.r12,g.r13,g.r14,g.r15] at e ⊢ <;> exact e

def Enter (r : Shape) : Prop :=
  ∀ (s : State) (z : Args) (a : Nat), s.rip=BitVec.ofNat 64 r.pc → In r s z a →
    bssEnd+3880≤z.sp → z.sp+r.frame+20≤2^47 → z.d<2^47 → z.sig<2^47 →
    z.layer<2^32 → z.kp<2^32 → r.sigLen z<2^32 →
    s.mem.accessible (z.sp-8) (8+r.frame+20) true →
    ReachesRet image (BitVec.ofNat 64 r.dig.pc) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+r.vec) ∧
      t.regs 6=BitVec.ofNat 64 a ∧ early r z t ∧ t.mem=preMem r s z

local macro "recover_start " v:term " nextPc " pc:num : tactic => `(tactic| (
  rintro s z a hp ⟨h4,h7,h6,h2,h1,h8,h9,hk,ht,hl⟩ lo hi hd hs ly kp sl hw
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at h4 hk ht hl hi hw
  have stack : s.regs 4=BitVec.ofNat 64 (z.sp+(($v:term).frame-8)) := by
    rw [h4];dsimp only [$v:term];bv_omega
  clear h4
  simp only [$v:term,Nat.reduceSub] at stack
  janus64_run until [$pc]
  apply ReachesRet.done rfl
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp [setRegF];bv_omega
  · simp [setRegF,$v:term];bv_omega
  · simp [early,Shape.n,Keys.Variant.n,Keys.q16,Keys.q24,Keys.q32,Portable.b16,Portable.b24,
      Portable.b32,setRegF,$v:term] <;> bv_omega
  · simp only [Nat.reducePow] at h6
    rw [h6];rfl))

theorem enter16 : Enter l16 := by recover_start l16 nextPc 0x2097d0
theorem enter24 : Enter l24 := by recover_start l24 nextPc 0x20fb70
theorem enter32 : Enter l32 := by recover_start l32 nextPc 0x216250

end Sha.Recover
end HarnessX86.Process
