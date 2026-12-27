import HarnessX86.ZSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

abbrev Z.applyPad (v : Z) := if v.n=16 then v.pad+28 else v.pad

def Clone (v : Z) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 v.clone → s.regs 4=BitVec.ofNat 64 sp →
    8≤sp → sp+v.s.save≤2^47 → s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+v.aa) ∧
      t.regs 6=BitVec.ofNat 64 (sp+v.acc) ∧ t.regs 2=208 ∧ saved s t ∧
      t.mem=s.mem.writeLE (sp-8) 8 v.back

def Pad (v : Z) : Prop :=
  ∀ (s : State) (sp pos : Nat), s.rip=BitVec.ofNat 64 v.applyPad → s.regs 4=BitVec.ofNat 64 sp →
    248≤sp → sp+v.s.save≤2^47 → s.mem.accessible (sp-248) (248+v.s.save) true →
    s.mem.readLE (sp+v.aa+200) 8=pos → pos<136 → (v.n=16 → s.regs 0=BitVec.ofNat 64 pos) →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+v.aa) ∧
      t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 14=s.regs 14 ∧
      t.mem=(pad s.mem (sp+v.aa) pos).writeLE (sp-8) 8 v.perm

macro "prf_clone " v:term : tactic => `(tactic| (
  rintro s sp pc h4 lo hi wr ⟨got,f⟩
  simp [$v:term,Z.s,SignHT.H.s,SignHT.H.c,SignF.S.frame] at hi
  janus64_run until [0x205990]
  all_goals repeat' first | apply And.intro | rfl | bv_omega))

macro "prf_pad " v:term " or " err:num : tactic => `(tactic| (
  intro s sp pos pc h4 lo hi wr hm ok h0
  simp [$v:term,Z.s,SignHT.H.s,SignHT.H.c,SignF.S.frame,Nat.add_assoc] at hi wr hm h0
  have hand := and_m8 pos (by omega)
  janus64_run [hand] until [0x21a3c0,$err]
  all_goals first | omega | skip
  all_goals repeat' apply And.intro
  all_goals first | bv_omega | (simp only [pad,xorAt,$v:term,hand,shift_eq,ofNat_readLE_one,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.reduceAdd,Nat.zero_add])
  all_goals first | rfl | (rw [show 8*(pos%8)=0 by omega,BitVec.shiftLeft_zero];rfl)))

theorem clone16 : Clone z16 := by prf_clone z16
theorem pad16 : Pad z16 := by prf_pad z16 or 0x219ff0
theorem clone24 : Clone z24 := by prf_clone z24
theorem pad24 : Pad z24 := by prf_pad z24 or 0x21cd48
theorem clone32 : Clone z32 := by prf_clone z32
theorem pad32 : Pad z32 := by prf_pad z32 or 0x220648
end PrfMsg
end HarnessX86.Process
