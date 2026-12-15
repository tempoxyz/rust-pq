import HarnessX86.FConfig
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

structure In (f : F) (z : Args) (s : State) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 (z.sp+f.frame-8)
  d : s.regs 7 = BitVec.ofNat 64 z.d
  a : s.regs 6 = BitVec.ofNat 64 z.a
  k : s.regs 2 = BitVec.ofNat 64 z.k
  sig : s.regs 1 = BitVec.ofNat 64 z.sig
  len : s.regs 8 = BitVec.ofNat 64 z.len
  md : s.regs 9 = BitVec.ofNat 64 z.md
  size : s.mem.readLE (z.sp+f.frame) 8 = z.bytes
  seed : s.mem.readLE (z.sp+f.frame+8) 8 = z.seed
  addr : s.mem.readLE (z.sp+f.frame+16) 8 = z.ad

def enterM (f : F) (z : Args) (s : State) :=
  let m := spill s (z.sp+f.acc+208) pushes
  let m := ((m.writeLE (z.sp+f.len) 8 z.len).writeLE (z.sp+f.sig) 8 z.sig).writeLE (z.sp+f.d) 8 z.d
  let m := m.writeLE (z.sp+f.num) 8 z.k
  let m := ((m.writeLE (z.sp+f.aa) 8 0).writeLE (z.sp+f.aa+8) 8 4).writeLE (z.sp+f.aa+16) 8 0
  let m := ((m.writeLE (z.sp+56) 4 z.a).writeLE (z.sp+40) 4 z.k).writeLE (z.sp+60) 4 z.a
  m.writeLE (z.sp+8) 4 z.bits.mask

def Enter (f : F) : Prop :=
  ∀ (s : State) (z : Args), s.rip = BitVec.ofNat 64 f.pc → In f z s →
    z.sp+f.frame+24 ≤ 2^47 → s.mem.accessible z.sp (f.frame+24) true →
    z.d < 2^47 → z.sig < 2^47 → z.len < 2^47 → 0 < z.a → z.a ≤ 14 → 0 < z.k → z.k ≤ 35 →
    ReachesRet image (BitVec.ofNat 64 f.b2.head) s fun t =>
      BaseB.Head f.b2 z.bits t 0 0 0 0 4 ∧ t.mem = enterM f z s

theorem digitMask : ∀ a, a < 15 →
    (~~~BitVec.setWidth 32 (BitVec.setWidth 64 (4294967295#32 <<< a))) = BitVec.ofNat 32 (2^a-1) := by
  decide +kernel

macro "f_entry " v:term " to " code:num bad:num : tactic => `(tactic| (
  rintro s z pc ⟨h4,h7,h6,h2,h1,h8,h9,hb,_,_⟩ hi hw d sig len az al kz kl
  simp only [$v:term,F.frame,Nat.add_assoc,Nat.reduceAdd] at hi hw hb h4
  have stack : s.regs 4 = BitVec.ofNat 64 (z.sp+(($v:term).acc+256)) := by rw [h4];dsimp only [$v:term];bv_omega
  clear h4
  have a5 : z.a &&& 31 = z.a := by rw [show 31 = 2^5-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  janus64_run [a5] until [$code,$bad]
  all_goals try (exfalso;bv_omega)
  all_goals try refine ReachesRet.done rfl ?_
  have mx : 2^z.a-1 < 4294967296 := by have := Nat.pow_le_pow_right (by decide : 0<2) al;omega
  simp only [digitMask z.a (by omega), BitVec.toNat_ofNat,Nat.reducePow,Nat.mod_eq_of_lt mx,
    Nat.mod_eq_of_lt (by omega : z.k < 4294967296),Nat.mod_eq_of_lt (by omega : z.a<32),
    Nat.mod_eq_of_lt (by omega : z.a < 4294967296)]
  refine ⟨⟨⟨⟨?_,rfl,rfl,rfl,rfl,?_⟩,rfl,?_,?_,?_,?_⟩,?_⟩,rfl⟩
  all_goals simp [$v:term,BaseB.rec16,BaseB.rec24,BaseB.rec32,Args.bits,BaseB.Args.mask,setRegF]
  all_goals bv_omega))

theorem enter16 : Enter f16 := by f_entry f16 to 0x21b05d 0x21b0c6
theorem enter24 : Enter f24 := by f_entry f24 to 0x21e5e3 0x21e65f
theorem enter32 : Enter f32 := by f_entry f32 to 0x221f1d 0x221f83

end Forest
end HarnessX86.Process
