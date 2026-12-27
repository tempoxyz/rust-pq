import HarnessX86.DFour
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

theorem flip64_0 (s : State) (sp a i n : Nat) (pc : s.rip=0x211645#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 12=BitVec.ofNat 64 a)
    (ix : s.regs 15=BitVec.ofNat 64 i) (sz : s.regs 13=BitVec.ofNat 64 n)
    (hi : i+128≤n) (ha : a+n≤2^47) (hs : sp+184≤2^47)
    (ne : sp+184≤a+i ∨ a+i+128≤sp+56)
    (hw : s.mem.accessible (sp+56) 128 true) (hr : s.mem.accessible (a+i) 128 false) :
    ReachesRet image (0x2116b6#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧
      Flips s.mem t.mem (a+i) (sp+56) 8 0 4 := by
  janus64_run until [0x2116b6]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+56) 8 0 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc,Nat.add_zero] at f ⊢
  exact f

theorem flip64_1 (s : State) (sp a i n : Nat) (pc : s.rip=0x2116b6#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 12=BitVec.ofNat 64 a)
    (ix : s.regs 15=BitVec.ofNat 64 i) (sz : s.regs 13=BitVec.ofNat 64 n)
    (hi : i+128≤n) (ha : a+n≤2^47) (hs : sp+184≤2^47)
    (ne : sp+184≤a+i ∨ a+i+128≤sp+56)
    (hw : s.mem.accessible (sp+56) 128 true) (hr : s.mem.accessible (a+i) 128 false) :
    ReachesRet image (0x21171e#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧
      Flips s.mem t.mem (a+i) (sp+56) 8 4 8 := by
  janus64_run until [0x21171e]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+56) 8 4 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc] at f ⊢
  exact f

theorem flip64_2 (s : State) (sp a i n : Nat) (pc : s.rip=0x21171e#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 12=BitVec.ofNat 64 a)
    (ix : s.regs 15=BitVec.ofNat 64 i) (sz : s.regs 13=BitVec.ofNat 64 n)
    (hi : i+128≤n) (ha : a+n≤2^47) (hs : sp+184≤2^47)
    (ne : sp+184≤a+i ∨ a+i+128≤sp+56)
    (hw : s.mem.accessible (sp+56) 128 true) (hr : s.mem.accessible (a+i) 128 false) :
    ReachesRet image (0x21178f#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧
      Flips s.mem t.mem (a+i) (sp+56) 8 8 12 := by
  janus64_run until [0x21178f]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+56) 8 8 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc] at f ⊢
  exact f

theorem flip64_3 (s : State) (sp a i n : Nat) (pc : s.rip=0x21178f#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 12=BitVec.ofNat 64 a)
    (ix : s.regs 15=BitVec.ofNat 64 i) (sz : s.regs 13=BitVec.ofNat 64 n)
    (hi : i+128≤n) (ha : a+n≤2^47) (hs : sp+184≤2^47)
    (ne : sp+184≤a+i ∨ a+i+128≤sp+56)
    (hw : s.mem.accessible (sp+56) 128 true) (hr : s.mem.accessible (a+i) 128 false) :
    ReachesRet image (0x211800#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 0=16#64 ∧
      Flips s.mem t.mem (a+i) (sp+56) 8 12 16 := by
  janus64_run until [0x211800]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+56) 8 12 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc] at f ⊢
  exact f

end Sha
end HarnessX86.Process
