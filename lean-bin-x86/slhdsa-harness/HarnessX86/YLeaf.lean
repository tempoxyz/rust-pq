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

def leafMem (m : Memory) (a : Nat) (z : Args) (i : Nat) :=
  let m := m.writeLE (a+8) 4 z.layer
  let m := m.writeLE a 8 z.tree
  let m := m.writeLE (a+12) 4 0
  let m := m.writeLE (a+16) 4 i
  m.writeLE (a+20) 8 0

def Leaf (c : Code) :=
  ∀ (z : Args) (s : State) (i : Nat), s.rip=BitVec.ofNat 64 c.leaf →
    In c z s i 0 → 8≤z.sp → z.sp+c.frame≤2^47 → i<2^32 → z.layer<2^32 → z.tree<2^64 →
    s.mem.accessible (z.sp-8) (c.frame+8) true →
    ReachesRet image (BitVec.ofNat 64 c.w.q.wots) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ Keys.argRegs (c.leafArgs z) t ∧
      t.mem=(leafMem s.mem (z.sp+c.adr) z i).writeLE (z.sp-8) 8 c.epilogue

macro "s2_leaf " n:term " toPC " k:term : tactic => `(tactic| (
  rintro z s i pc ⟨⟨h7,h6,h2,h1,h8,h9⟩,h4,ly⟩ lo hi ix hl ht hw
  simp [Code.frame,$n:term] at pc ly hi hw
  change ReachesRet image ($k:term : W64) s _
  janus64_run until [$k:term]
  simp [Keys.argRegs,Code.leafArgs,$n:term,h7,h6,h8,setRegF,leafMem,Nat.add_assoc,
    Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ix]
  all_goals repeat' first | constructor | bv_omega | rfl))

theorem leaf16 : Leaf n16 := by s2_leaf n16 toPC 0x20b600
theorem leaf24 : Leaf n24 := by s2_leaf n24 toPC 0x2119d0
theorem leaf32 : Leaf n32 := by s2_leaf n32 toPC 0x218030
theorem leafCode (g : known c) : Leaf c := by
  rcases g with rfl|rfl|rfl
  · exact leaf16
  · exact leaf24
  · exact leaf32

theorem leafMem_ok (m : Memory) (a : Nat) (z : Args) (i : Nat)
    (hl : z.layer<2^32) (ht : z.tree<2^64) (hi : i<2^32) :
    MemFrame m (leafMem m a z i) [(a,a+28)] ∧
    adrs (leafMem m a z i) a = {z.addr.setTypeAndClear Spec.WOTS_HASH with keypair:=i} := by
  unfold leafMem
  constructor
  · iterate 5 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp (disch := omega) only [adrs,readLE_writeLE_disjoint,readLE_writeLE_self]
  simp (disch := omega) only [Janus.Arm64.Memory.readLE_writeLE_inside,Nat.zero_div,Nat.zero_mod]
  rw [Nat.mod_eq_of_lt (show z.layer<256^4 from hl),Nat.mod_eq_of_lt (show z.tree<256^8 from ht),
    Nat.mod_eq_of_lt (show i<256^4 from hi)]
  try rfl

end Sha.Tree
end HarnessX86.Process
