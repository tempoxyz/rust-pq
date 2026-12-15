import HarnessX86.QPaint
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

theorem mark32 : Mark q32 := by
  intro s sp pc h4 hs hw
  change s.rip=0x216df4#64 at pc
  janus64_run until [0x216fc3]
  exact ReachesRet.done rfl ⟨rfl,rfl⟩

end Sha.Keys
end HarnessX86.Process
