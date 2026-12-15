import HarnessX86.GSeed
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

def clear16 (s : State) (sp h : Nat) :=
  let m := (savedMem g16 s sp).writeLE (sp+24) 8 (sp+624)
  let m := m.writeLE (sp+20) 4 h
  let m := m.writeLE (sp+384) 16 0
  let m := m.writeLE (sp+368) 16 0
  let m := m.writeLE (sp+352) 16 0
  let m := m.writeLE (sp+336) 16 0
  let m := m.writeLE (sp+320) 16 0
  let m := m.writeLE (sp+304) 16 0
  let m := m.writeLE (sp+288) 16 0
  let m := m.writeLE (sp+272) 16 0
  let m := m.writeLE (sp+256) 16 0
  let m := m.writeLE (sp+240) 16 0
  let m := m.writeLE (sp+224) 16 0
  let m := m.writeLE (sp+208) 16 0
  m

theorem clear16_ok (s : State) (sp h : Nat) (hh : h≤9) (hi : sp+688≤2^47) :
    MemFrame (savedMem g16 s sp) (clear16 s sp h) [(sp+20,sp+400)] ∧
    (clear16 s sp h).readLE (sp+20) 4=h ∧ (clear16 s sp h).readLE (sp+24) 8=sp+624 := by
  unfold clear16
  constructor
  · iterate 14 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Nat.mod_eq_of_lt,true_and]

theorem first16 (s : State) (sp d h : Nat) (pc : s.rip=0x218b30#64) (r : Regs g16 s sp d h)
    (hh : h≤9) (al : sp%16=0) (hi : sp+688≤2^47)
    (hw : s.mem.accessible sp 464 true) :
    ReachesRet image 0x218bc0 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 7=BitVec.ofNat 64 d ∧
      t.regs 1=BitVec.ofNat 64 (sp+464) ∧ t.regs 14=BitVec.ofNat 64 (sp+496) ∧
      t.xmm 0=0#128 ∧ t.mem=clear16 s sp h := by
  obtain ⟨r4,r7,r6,r2,r1,r8⟩ := r
  simp [Nat.add_assoc] at r4 r2 r1 r8
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x218bc0]
  simp [clear16,Nat.mod_eq_of_lt (show h<4294967296 by omega)]
  all_goals repeat' first | constructor | bv_omega | rfl

theorem next16 (s : State) (sp : Nat) (p : Spec.Params) (pc : s.rip=0x218dd1#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h1 : s.regs 1=BitVec.ofNat 64 (sp+464))
    (h7 : s.regs 7=BitVec.ofNat 64 (p.d-1)) (h14 : s.regs 14=BitVec.ofNat 64 (sp+496))
    (arg : s.mem.readLE (sp+20) 4=p.hp) (hd : p.d≤22) (hh : p.hp≤9)
    (lo : 8≤sp) (hi : sp+688≤2^47) (hw : s.mem.accessible (sp-8) 32 true) :
    ReachesRet image 0x20a930 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ X.Regs (args g16 sp p) t 0 p.hp ∧ persist g16 sp t ∧
      t.mem=(s.mem.writeLE sp 4 (p.d-1)).writeLE (sp-8) 8 0x218df5 := by
  janus64_run until [0x20a930]
  have small : p.d-1<4294967296 := by omega
  refine ⟨by bv_omega,?_,?_,?_⟩
  · constructor <;> simp [args,setRegF] <;> bv_omega
  · simp [persist,setRegF,h14]
  · simp [Nat.mod_eq_of_lt small]

end Sha.Gen
end HarnessX86.Process
