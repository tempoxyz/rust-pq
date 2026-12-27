import HarnessX86.DState
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
namespace W64
open Spec.SHA512 (Word schedule compress)
variable {v : List Word} {z : Vector} {p : Nat}

def scratch (m : Memory) (sp : Nat) (v : List Word) :=
  let m := m.writeLE sp 8 v[1]!.toNat
  let m := m.writeLE (sp+8) 8 v[2]!.toNat
  let m := m.writeLE (sp+16) 8 v[3]!.toNat
  let m := m.writeLE (sp+32) 8 v[5]!.toNat
  let m := m.writeLE (sp+40) 8 v[6]!.toNat
  let m := m.writeLE (sp+48) 8 v[7]!.toNat
  let m := m.writeLE (sp+24) 8 v[4]!.toNat
  m

def cache (s : State) (sp : Nat) (v : List Word) :=
  s.regs 12=v[0]! ∧
  s.mem.readLE sp 8 = v[1]!.toNat ∧
  s.mem.readLE (sp+8) 8 = v[2]!.toNat ∧
  s.mem.readLE (sp+16) 8 = v[3]!.toNat ∧
  s.mem.readLE (sp+24) 8 = v[4]!.toNat ∧
  s.mem.readLE (sp+32) 8 = v[5]!.toNat ∧
  s.mem.readLE (sp+40) 8 = v[6]!.toNat ∧
  s.mem.readLE (sp+48) 8 = v[7]!.toNat

theorem scratch_ok (m : Memory) (sp : Nat) (v : List Word) :
    MemFrame m (scratch m sp v) [(sp,sp+56)] := by
  unfold scratch
  iterate 7 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem cache_ok (r : s.regs 12=v[0]!) (m : s.mem=scratch m0 sp v) : cache s sp v := by
  refine ⟨r,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [m,scratch]
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
    rw [readLE_self8]

theorem init (s : State) (sp p : Nat) (pc : s.rip=0x21186b#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h14 : s.regs 14=BitVec.ofNat 64 p)
    (hi : sp+56≤2^47) (hp : p+64≤2^47)
    (hw : s.mem.accessible sp 56 true) (hr : s.mem.accessible p 64 false)
    (b : Bank s.mem p v) (hv : v.length=8) :
    ReachesRet image 0x2118c0 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 1=0#64 ∧ t.regs 3=s.regs 3 ∧
      inRegs rd2118c0 t (beginState v) ∧ t.regs 12=v[0]! ∧ t.mem=scratch s.mem sp v := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ := bank_eight b hv
  janus64_run until [0x2118c0]
  all_goals simp [setRegF,rd2118c0,inRegs,beginState,scratch]

end W64

end Sha
end HarnessX86.Process
