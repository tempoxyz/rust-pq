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

theorem lastSingle (s : State) (sp a : Nat) (pc : s.rip=0x217b00#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h14 : s.regs 14=BitVec.ofNat 64 (a+86))
    (h13 : s.regs 13=2112#64)
    (hs : sp+2432≤2^47) (ha : a+4288≤2^47)
    (hw : s.mem.accessible sp 2432 true) (hr : s.mem.accessible a 4288 false) :
    ReachesRet image 0x217b4a s fun t =>
      Still s t ∧ MemFrame s.mem t.mem [(sp+2262,sp+2294)] ∧
      outBytes t.mem (sp+2262) 32=values s.mem a 32 66 1 := by
  have raw : ReachesRet image 0x217b4a s fun t =>
      t.regs=s.regs ∧ t.mem=copyMem s.mem (sp+2262) (a+4246) 32 := by
    janus64_run until [0x217b4a,0x217b00]
    rw [← store32]
  refine raw.mono ?_
  rintro t ⟨rt,mt⟩
  rw [mt]
  refine ⟨by simp [Still,rt],?_,?_⟩
  · simpa [Nat.add_assoc] using copy_frame s.mem (sp+2262) (a+4246) 32
  · rw [out_copy];simp [values,List.range_succ,Nat.add_assoc]

end Sha.Thash
end HarnessX86.Process
