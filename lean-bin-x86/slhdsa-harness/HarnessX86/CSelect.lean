import HarnessX86.CFront
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def logM (r : C) (m : Memory) (sp i d : Nat) :=
  ((m.writeLE (sp+r.stamp) 4 i).writeLE (sp+r.spill) 8 i).writeLE (sp+r.turns) 4 d

def Select (r : C) : Prop :=
  ∀ (s : State) (sp dp i d : Nat), s.rip=BitVec.ofNat 64 r.derive →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs r.tag = BitVec.ofNat 64 i → s.regs r.clearReg = 0 →
    i<256 → d<16 → sp+r.v.save ≤ 2^47 → dp+4*i+4 ≤ sp →
    s.mem.accessible sp r.v.save true → s.mem.accessible (dp+4*i) 4 false →
    s.mem.readLE (sp+r.tab) 8=dp → s.mem.readLE (dp+4*i) 4=d →
    ReachesRet image (BitVec.ofNat 64 (if d=0 then r.done else r.branch)) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ t.mem = logM r s.mem sp i d

def Spin (r : C) : Prop :=
  ∀ (s : State) (sp i : Nat), s.rip=BitVec.ofNat 64 r.branch → s.regs 4 = BitVec.ofNat 64 sp →
    i<256 → sp+r.v.save ≤ 2^47 → s.mem.accessible sp r.v.save true →
    s.mem.readLE (sp+r.stamp) 4=i →
    ReachesRet image (BitVec.ofNat 64 r.body) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ kept s t ∧ t.regs r.ar=s.regs r.ar ∧
      t.regs r.ir = BitVec.ofNat 64 (i*2^24) ∧ t.regs r.jr=0 ∧ t.mem=s.mem

macro "sc_test " v:term " to " skip:num body:num bad:num : tactic => `(tactic| (
  intro s sp p i d pc h4 hi hz lt dl up lo wr rd pt val
  simp [C.clearReg,$v:term] at hi hz up wr pt ⊢
  have atI : s.mem.readLE (p+i*4) 4=d := by rw [Nat.mul_comm i,val]
  janus64_run until [$skip,$body,$bad]
  all_goals
    first
    | bv_omega
    | split <;> first | apply ReachesRet.done rfl | bv_omega
      all_goals simp [logM,saved,setRegF,hi,h4,Nat.mod_eq_of_lt (by omega : i<4294967296),
        Nat.mod_eq_of_lt (by omega : i<18446744073709551616),Nat.mod_eq_of_lt (by omega : d<4294967296)]))

macro "sc_spin " v:term " to " hd:num : tactic => `(tactic| (
  intro s sp i pc h4 hi up wr data
  simp only [$v:term] at data up wr
  janus64_run until [$hd]
  simp [setRegF,kept,W.small_rev i hi,Nat.mod_eq_of_lt (by omega : i<4294967296)]
  all_goals bv_omega))

theorem select16 : Select c16 := by sc_test c16 to 0x219d4d 0x219a57 0x21a30d
theorem spin16 : Spin c16 := by sc_spin c16 to 0x219a70
theorem select24 : Select c24 := by sc_test c24 to 0x21d881 0x21d51d 0x21deda
theorem spin24 : Spin c24 := by sc_spin c24 to 0x21d558
theorem select32 : Select c32 := by sc_test c32 to 0x2211a1 0x220e3c 0x22181c
theorem spin32 : Spin c32 := by sc_spin c32 to 0x220e75

end SignChain
end HarnessX86.Process
