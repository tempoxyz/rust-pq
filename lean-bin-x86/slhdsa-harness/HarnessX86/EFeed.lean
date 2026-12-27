import HarnessX86.ESeedCore
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

def lowRegs (s : State) (v : List Spec.SHA256.Word) :=
  s.regs 13=BitVec.setWidth 64 v[0]! ∧
  s.regs 15=BitVec.setWidth 64 v[1]! ∧
  s.regs 5=BitVec.setWidth 64 v[2]! ∧
  s.regs 14=BitVec.setWidth 64 v[3]! ∧
  s.regs 12=BitVec.setWidth 64 v[4]! ∧
  s.regs 3=BitVec.setWidth 64 v[5]!

theorem lowRegs.pass {v : List Spec.SHA256.Word} (h : lowRegs s v) (g : saved s t) : lowRegs t v := by
  obtain ⟨h13,h15,h5,h14,h12,h3⟩ := h
  exact ⟨g.r13.trans h13,g.r15.trans h15,g.r5.trans h5,g.r14.trans h14,g.r12.trans h12,g.r3.trans h3⟩

def top2 (m : Memory) (sp : Nat) (v : List Spec.SHA256.Word) :=
  (m.writeLE (sp+8) 4 v[6]!.toNat).writeLE (sp+12) 4 v[7]!.toNat

theorem feed_iv (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    W32.feed Spec.SHA256.H0 (a0,a1,a2,a3,a4,a5,a6,a7) =
    [a0 + 0x6a09e667#32,a1 + 0xbb67ae85#32,a2 + 0x3c6ef372#32,a3 + 0xa54ff53a#32,a4 + 0x510e527f#32,a5 + 0x9b05688c#32,a6 + 0x1f83d9ab#32,a7 + 0x5be0cd19#32] := by
  change [0x6a09e667#32 + a0,0xbb67ae85#32 + a1,0x3c6ef372#32 + a2,0xa54ff53a#32 + a3,0x510e527f#32 + a4,0x9b05688c#32 + a5,0x1f83d9ab#32 + a6,0x5be0cd19#32 + a7]=_
  rw [BitVec.add_comm _ a0,
      BitVec.add_comm _ a1,
      BitVec.add_comm _ a2,
      BitVec.add_comm _ a3,
      BitVec.add_comm _ a4,
      BitVec.add_comm _ a5,
      BitVec.add_comm _ a6,
      BitVec.add_comm _ a7]

theorem store_pair (m : Memory) (a b : Nat) {x y z u : Nat} (h1 : x=y) (h2 : z=u) :
    (m.writeLE a 4 x).writeLE b 4 z=(m.writeLE a 4 y).writeLE b 4 u := by rw [h1,h2]

theorem feed24 (s : State) (sp : Nat) (z : W32.Vector) (pc : s.rip=0x20e828#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (hs : sp+16≤2^47) (hw : s.mem.accessible (sp+8) 8 true)
    (g : mirrors rd20e7a0 s) (cur : W32.inRegs rd20e7a0 s z) :
    ReachesRet image 0x20e868 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 9=s.regs 9 ∧
      lowRegs t (W32.feed Spec.SHA256.H0 z) ∧ t.mem=top2 s.mem sp (W32.feed Spec.SHA256.H0 z) := by
  rcases z with ⟨a,b,c,d,e,f,g',h⟩
  simp only [W32.inRegs,rd20e7a0] at cur
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := cur
  have x15 := (g 15 2 (by decide)).trans rb
  have x3 := (g 3 6 (by decide)).trans rf
  janus64_run until [0x20e868]
  simp (config := {decide := true}) only [setRegF,ite_false,ite_true,lowRegs,top2,BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  rw [feed_iv]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  simp only [Nat.mod_add_mod]
  refine store_pair _ _ _ ?_ ?_
  · exact (BitVec.toNat_add g' 0x1f83d9ab#32).symm
  · exact (BitVec.toNat_add h 0x5be0cd19#32).symm

theorem feed32 (s : State) (sp : Nat) (z : W32.Vector) (pc : s.rip=0x214ed8#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (hs : sp+16≤2^47) (hw : s.mem.accessible (sp+8) 8 true)
    (g : mirrors rd214e50 s) (cur : W32.inRegs rd214e50 s z) :
    ReachesRet image 0x214f18 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 9=s.regs 9 ∧
      lowRegs t (W32.feed Spec.SHA256.H0 z) ∧ t.mem=top2 s.mem sp (W32.feed Spec.SHA256.H0 z) := by
  rcases z with ⟨a,b,c,d,e,f,g',h⟩
  simp only [W32.inRegs,rd214e50] at cur
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := cur
  have x15 := (g 15 2 (by decide)).trans rb
  have x3 := (g 3 6 (by decide)).trans rf
  janus64_run until [0x214f18]
  simp (config := {decide := true}) only [setRegF,ite_false,ite_true,lowRegs,top2,BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  rw [feed_iv]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  simp only [Nat.mod_add_mod]
  refine store_pair _ _ _ ?_ ?_
  · exact (BitVec.toNat_add g' 0x1f83d9ab#32).symm
  · exact (BitVec.toNat_add h 0x5be0cd19#32).symm

end Sha.Seed
end HarnessX86.Process
