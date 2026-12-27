import HarnessX86.USeries
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

theorem two (s : State) (sp a i : Nat) (pc : s.rip=0x217b00#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h14 : s.regs 14=BitVec.ofNat 64 (a+86))
    (h13 : s.regs 13=BitVec.ofNat 64 (32*i)) (hi : i+2≤67)
    (hs : sp+2432≤2^47) (ha : a+4288≤2^47) (ne : sp+2432≤a ∨ a+4288≤sp)
    (hw : s.mem.accessible sp 2432 true) (hr : s.mem.accessible a 4288 false) :
    ReachesRet image 0x217b00 s fun t =>
      t.regs 14=BitVec.ofNat 64 (a+86) ∧ t.regs 13=BitVec.ofNat 64 (32*(i+2)) ∧
      Still s t ∧ t.mem=pair s.mem (sp+150+32*i) (a+64*i+22) := by
  rw [show (0x217b00 : W64)=BitVec.ofNat 64 (if i+2≤67 then 0x217b00 else 0x217b4a) by rw [ite_eq_left hi] <;> rfl]
  janus64_run until [0x217b4a,0x217b00]
  all_goals rw [ite_eq_left hi]
  all_goals first | apply ReachesRet.done rfl | bv_omega
  refine ⟨h14,?_,by simp [Still,setRegF],?_⟩
  · simp [setRegF];bv_omega
  · dsimp only
    unfold pair
    rw [show a+86+32*i*2-48=a+64*i+22+16 by omega,
      show a+86+32*i*2-64=a+64*i+22 by omega,
      show a+86+32*i*2+16=a+64*i+22+80 by omega,
      show a+86+32*i*2=a+64*i+22+64 by omega,
      show sp+(32*i+166)=sp+150+32*i+16 by omega,
      show sp+(32*i+150)=sp+150+32*i by omega,
      show sp+(32*i+198)=sp+150+32*i+48 by omega,
      show sp+(32*i+182)=sp+150+32*i+32 by omega]

end Sha.Thash
end HarnessX86.Process
