import HarnessX86.FTable
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def leafM (f : F) (z : Args) (m : Memory) (i j k : Nat) :=
  let a := z.sp+f.aa
  let m := ((m.writeLE (a+8) 4 z.layer).writeLE a 8 z.tree).writeLE (a+12) 4 3
  let m := ((m.writeLE (a+16) 4 z.kp).writeLE (a+20) 4 0).writeLE (a+24) 4 j
  ((m.writeLE (z.sp+40) 8 k).writeLE (z.sp+f.idx) 8 i).writeLE (z.sp-8) 8 f.leaf

def ToLeaf (f : F) (pc : Nat) : Prop :=
  ∀ (s : State) (z : Args) (p i j k : Nat), s.rip = BitVec.ofNat 64 pc → Core f z s →
    s.regs 15 = BitVec.ofNat 64 j → s.regs 2 = BitVec.ofNat 64 i → s.regs 1 = BitVec.ofNat 64 k →
    i < 35 → j < 2^32 → k < 525 → k*f.n+f.n ≤ z.len → z.sig+z.len ≤ 2^47 →
    8 ≤ z.sp → z.sp+f.acc ≤ 2^47 → s.mem.accessible (z.sp-8) (8+f.acc) true →
    z.tree < 2^64 → z.layer < 2^32 → z.kp < 2^32 → Table f z s.mem p →
    ReachesRet image (BitVec.ofNat 64 f.hash.entry) s fun t =>
      saved s t ∧ t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+f.x) ∧
      t.regs 6 = BitVec.ofNat 64 z.seed ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+f.aa) ∧
      t.regs 1 = BitVec.ofNat 64 (z.sig+k*f.n) ∧ t.mem = leafM f z s.mem i j k

macro "f_call " v:term " to " dst:num bad:num : tactic => `(tactic| (
  rintro s z p i j k pc ⟨h4,h13,h5,ha,hb⟩ h15 h2 h1 il jl kl len upper lo hi hw tr ly kp ⟨h24,h20,h52,_,_,ht,hl,hs,_⟩
  simp only [$v:term,Nat.reduceAdd] at ha hb len hi hw ht hl hs
  have rc : k*8+k*16=k*24 := by omega
  janus64_run [rc] until [$dst,$bad]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals simp [saved,setRegF,rc]
  refine ⟨by bv_omega,by bv_omega,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : k<18446744073709551616),Nat.mod_eq_of_lt (by omega : z.sig<18446744073709551616)]
    all_goals first | omega | (congr 1;omega)
  · rw [Nat.mod_eq_of_lt (show z.layer < 4294967296 from ly),
      Nat.mod_eq_of_lt (show z.kp < 4294967296 from kp),Nat.mod_eq_of_lt (show j < 4294967296 from jl)]
    rfl))

theorem call16 : ToLeaf f16 0x21b1e1 := by f_call f16 to 0x21acf0 0x21ba39
theorem call24 : ToLeaf f24 0x21e77e := by f_call f24 to 0x21e2a0 0x21f18d
theorem call32 : ToLeaf f32 0x22208b := by f_call f32 to 0x221bd0 0x222a5a

end Forest
end HarnessX86.Process
