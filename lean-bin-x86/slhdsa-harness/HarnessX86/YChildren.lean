import HarnessX86.YEntry
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

def tmp (c : Code) (z : Args) (s : State) (i h : Nat) :=
  s.regs 5=BitVec.ofNat 64 h ∧ s.regs 15=BitVec.ofNat 64 z.sk ∧
  if c.size=16 then
    s.regs 3=BitVec.ofNat 64 z.layer ∧ s.regs 12=BitVec.ofNat 64 z.seed ∧
    s.regs 13=BitVec.ofNat 64 z.tree ∧ s.regs 14=BitVec.ofNat 64 i
  else
    s.regs 3=BitVec.ofNat 64 (h+1) ∧ s.regs 12=BitVec.ofNat 64 z.tree ∧
    s.regs 13=BitVec.ofNat 64 i ∧ s.regs 14=BitVec.ofNat 64 z.seed

theorem tmp.pass (r : tmp c z s i h) (g : saved s t) : tmp c z t i h := by
  unfold tmp
  rw [g.r3,g.r5,g.r12,g.r13,g.r14,g.r15];exact r

def leftMem (c : Code) (m : Memory) (z : Args) (h : Nat) :=
  if c.size=16 then
    let m := m.writeLE z.sp 4 z.layer
    let m := m.writeLE (z.sp+48) 8 z.d
    m.writeLE (z.sp+40) 8 (h+1)
  else (m.writeLE (z.sp+16) 8 z.d).writeLE z.sp 4 z.layer

def Left (c : Code) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 c.body →
    In c z s i (h+1) → 8≤z.sp → z.sp+c.frame≤2^47 → z.d < 2^47 →
    2*i+1<2^32 → h+1<2^32 → z.layer<2^32 → s.mem.accessible (z.sp-8) 64 true →
    ReachesRet image (BitVec.ofNat 64 c.entry) s fun t =>
      Regs (c.child z 0) t (2*i) h ∧ tmp c z t i h ∧
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.mem=(leftMem c s.mem z h).writeLE (z.sp-8) 8 c.left

def Right (c : Code) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 c.left →
    s.regs 4=BitVec.ofNat 64 z.sp → tmp c z s i h →
    8≤z.sp → z.sp+c.frame+4≤2^47 → 2*i+1<2^32 → h<2^32 → z.layer<2^32 →
    s.mem.accessible (z.sp-8) (c.frame+12) true → s.mem.readLE (z.sp+c.frame) 4=z.layer →
    ReachesRet image (BitVec.ofNat 64 c.entry) s fun t =>
      Regs (c.child z 1) t (2*i+1) h ∧ tmp c z t i h ∧
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧
      t.mem=(s.mem.writeLE z.sp 4 z.layer).writeLE (z.sp-8) 8 c.right

theorem left16 : Left n16 := by
  rintro z s i h pc ⟨⟨h7,h6,h2,h1,h8,h9⟩,h4,ly⟩ lo up hd hi hh hl hw
  simp [Code.frame,n16] at pc up ly
  change ReachesRet image (0x20a930 : W64) s _
  janus64_run until [0x20a930]
  refine ⟨?_,?_,by bv_omega,?_⟩
  · constructor <;> simp [Code.child,n16,setRegF,h6,h8,h9] <;> bv_omega
  · simp [tmp,Code.size,n16,Thash.u16,Keys.q16,Keys.Variant.n,Portable.b16,setRegF,ly]
    all_goals repeat' first | constructor | bv_omega
  · simp [leftMem,Code.size,n16,Thash.u16,Keys.q16,Keys.Variant.n,Portable.b16,Nat.mod_eq_of_lt hl]

theorem right16 : Right n16 := by
  intro z s i h pc h4 r lo up hi hh hl hw arg
  simp [tmp,Code.size,Code.frame,n16,Thash.u16,Keys.q16,Keys.Variant.n,Portable.b16] at r pc up hw arg
  obtain ⟨h5,h15,h3,h12,h13,h14⟩ := r
  change ReachesRet image (0x20a930 : W64) s _
  janus64_run until [0x20a930]
  refine ⟨?_,?_,by bv_omega,?_⟩
  · constructor <;> simp [Code.child,Code.size,n16,Thash.u16,Keys.q16,Keys.Variant.n,Portable.b16,setRegF] <;> bv_omega
  · simp [tmp,Code.size,n16,Thash.u16,Keys.q16,Keys.Variant.n,Portable.b16,setRegF,h3,h5,h12,h13,h14,h15]
  · simp [n16,Nat.mod_eq_of_lt hl]

theorem left24 : Left n24 := by
  rintro z s i h pc ⟨⟨h7,h6,h2,h1,h8,h9⟩,h4,ly⟩ lo up hd hi hh hl hw
  simp [Code.frame,n24] at pc up ly
  change ReachesRet image (0x210d40 : W64) s _
  janus64_run until [0x210d40]
  refine ⟨?_,?_,by bv_omega,?_⟩
  · constructor <;> simp [Code.child,n24,setRegF,h6,h8,h9] <;> bv_omega
  · simp [tmp,Code.size,n24,Thash.u24,Keys.q24,Keys.Variant.n,Portable.b24,setRegF]
    all_goals repeat' first | constructor | bv_omega
  · simp [leftMem,Code.size,n24,Thash.u24,Keys.q24,Keys.Variant.n,Portable.b24,Nat.mod_eq_of_lt hl]

theorem right24 : Right n24 := by
  intro z s i h pc h4 r lo up hi hh hl hw arg
  simp [tmp,Code.size,Code.frame,n24,Thash.u24,Keys.q24,Keys.Variant.n,Portable.b24] at r pc up hw arg
  obtain ⟨h5,h15,h3,h12,h13,h14⟩ := r
  change ReachesRet image (0x210d40 : W64) s _
  janus64_run until [0x210d40]
  refine ⟨?_,?_,by bv_omega,?_⟩
  · constructor <;> simp [Code.child,Code.size,n24,Thash.u24,Keys.q24,Keys.Variant.n,Portable.b24,setRegF] <;> bv_omega
  · simp [tmp,Code.size,n24,Thash.u24,Keys.q24,Keys.Variant.n,Portable.b24,setRegF,h3,h5,h12,h13,h14,h15]
  · simp [n24,Nat.mod_eq_of_lt hl]

theorem left32 : Left n32 := by
  rintro z s i h pc ⟨⟨h7,h6,h2,h1,h8,h9⟩,h4,ly⟩ lo up hd hi hh hl hw
  simp [Code.frame,n32] at pc up ly
  change ReachesRet image (0x217500 : W64) s _
  janus64_run until [0x217500]
  refine ⟨?_,?_,by bv_omega,?_⟩
  · constructor <;> simp [Code.child,n32,setRegF,h6,h8,h9] <;> bv_omega
  · simp [tmp,Code.size,n32,Thash.u32,Keys.q32,Keys.Variant.n,Portable.b32,setRegF]
    all_goals repeat' first | constructor | bv_omega
  · simp [leftMem,Code.size,n32,Thash.u32,Keys.q32,Keys.Variant.n,Portable.b32,Nat.mod_eq_of_lt hl]

theorem right32 : Right n32 := by
  intro z s i h pc h4 r lo up hi hh hl hw arg
  simp [tmp,Code.size,Code.frame,n32,Thash.u32,Keys.q32,Keys.Variant.n,Portable.b32] at r pc up hw arg
  obtain ⟨h5,h15,h3,h12,h13,h14⟩ := r
  change ReachesRet image (0x217500 : W64) s _
  janus64_run until [0x217500]
  refine ⟨?_,?_,by bv_omega,?_⟩
  · constructor <;> simp [Code.child,Code.size,n32,Thash.u32,Keys.q32,Keys.Variant.n,Portable.b32,setRegF] <;> bv_omega
  · simp [tmp,Code.size,n32,Thash.u32,Keys.q32,Keys.Variant.n,Portable.b32,setRegF,h3,h5,h12,h13,h14,h15]
  · simp [n32,Nat.mod_eq_of_lt hl]

end Sha.Tree
end HarnessX86.Process
