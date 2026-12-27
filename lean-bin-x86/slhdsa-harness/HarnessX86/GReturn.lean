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

def Return (r : Row) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.k.storesEnd →
    s.regs 4 = BitVec.ofNat 64 sp → sp+r.k.gap+192 ≤ 2^47 →
    s.mem.accessible sp r.k.gap true →
    s.mem.readLE (sp+r.k.frame-56) 8 = sp+r.k.gap →
    s.mem.readLE (sp+r.k.frame-32) 8 = sp+r.k.gap+128 →
    s.mem.readLE (sp+r.k.frame-8) 8 = r.k.wrapRet →
    s.mem.readLE (sp+r.k.gap-8) 8 = r.apiRet →
    ReachesRet image 0x205900 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+r.k.gap-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.k.gap) ∧
      t.regs 6 = BitVec.ofNat 64 (4*r.k.n) ∧ t.regs 14 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.mem = s.mem.writeLE (sp+r.k.gap-8) 8 r.k.written

macro "gen_ret" : tactic => `(tactic| (
  intro s sp pc h4 hi hw sv3 sv14 ra ra'
  simp [Nat.add_assoc] at sv3 sv14 ra ra' hi hw ⊢
  janus64_run until [0x205900]
  all_goals bv_omega))

theorem ret0 : Return r0 := by gen_ret
theorem ret1 : Return r1 := by gen_ret
theorem ret2 : Return r2 := by gen_ret
theorem ret3 : Return r3 := by gen_ret
theorem ret4 : Return r4 := by gen_ret
theorem ret5 : Return r5 := by gen_ret

def Public (k : Variant) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 k.written →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 14 = BitVec.ofNat 64 (sp+128) →
    ReachesRet image 0x204aa3 s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 7 = BitVec.ofNat 64 (sp+128) ∧
      t.regs 6 = BitVec.ofNat 64 (2*k.n) ∧ t.mem = s.mem

theorem pub16 : Public g16 := K.pub16
theorem pub24 : Public g24 := K.pub24
theorem pub32 : Public g32 := K.pub32
end Sha.Gen
end HarnessX86.Process
