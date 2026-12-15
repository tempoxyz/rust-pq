import HarnessX86.GConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}
variable {k : Variant} {r : Row}

def Api (r : Row) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 (target r.id) → s.regs 0 = 0 →
    s.regs 1 = BitVec.ofNat 64 (3*r.k.n) → s.regs 4 = BitVec.ofNat 64 (sp+r.k.gap) →
    bssEnd ≤ sp → sp+r.k.gap+192 ≤ 2^47 → sp%16 = 0 →
    s.mem.accessible sp (r.k.gap+192) true → s.mem.accessible src 96 false →
    ReachesRet image (BitVec.ofNat 64 r.k.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+r.k.frame-8) ∧ t.regs 7 = BitVec.ofNat 64 r.p.d ∧
      t.regs 6 = BitVec.ofNat 64 r.p.hp ∧ t.regs 2 = BitVec.ofNat 64 (sp+r.k.frame) ∧
      t.regs 1 = BitVec.ofNat 64 (sp+r.k.gap) ∧ t.regs 8 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.regs 3 = BitVec.ofNat 64 (sp+r.k.gap) ∧ t.regs 14 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.mem = apiMem r s.mem sp

macro "gen_api " en:num start:num : tactic => `(tactic| (
  intro s sp pc op len h4 lo hi hal hw ha
  change s.rip = BitVec.ofNat 64 $en at pc
  simp [src,bssEnd,inputBase,inputSize,Nat.add_assoc] at len h4 lo hi hw ha ⊢
  have align : ∀ k : Nat, (sp+k)%16 = k%16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  have shifted : ∀ k : Nat, (sp+496+k)%16=k%16 := by
    intro k;rw [Nat.add_assoc,align];omega
  janus64_run [align,shifted] until [$start]
  refine ⟨by bv_omega,rfl,rfl,by bv_omega,by bv_omega,by bv_omega,?_⟩
  simp [apiMem,initOut,src,Nat.add_assoc]
  all_goals first
  | rw [highFirst _ s.mem (sp+208) src 8]
  | rw [highFirst _ s.mem (sp+224) src 16]
  | rfl))

theorem api0 : Api r0 := by gen_api 0x20458d 0x218b30
theorem api1 : Api r1 := by gen_api 0x204890 0x218b30
theorem api2 : Api r2 := by gen_api 0x204755 0x218e60
theorem api3 : Api r3 := by gen_api 0x2047be 0x218e60
theorem api4 : Api r4 := by gen_api 0x20467a 0x218f50
theorem api5 : Api r5 := by gen_api 0x2048f9 0x218f50
end Sha.Gen
end HarnessX86.Process
