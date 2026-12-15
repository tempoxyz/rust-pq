import HarnessX86.QStep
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

theorem write16 : Write q16 := by
  intro s z ad i hi pc r hs ha hne hw hr
  obtain ⟨h1,h2,h6,h7,h8,h9,v⟩ := r
  have xmm := v rfl
  simp only [Variant.l,Variant.n,q16,Portable.b16,Nat.reduceMul,Nat.reduceAdd] at hi pc ha hne hr
  change ReachesRet image (BitVec.ofNat 64 (if i+1=35 then 0x20a331 else 0x20a2e0)) s _
  janus64_run until [0x20a331,0x20a2e0]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨?_,by simp [Kept,setRegF],?_⟩
    · simp [preparing,Variant.n,q16,Portable.b16,setRegF,setXmmF]
      all_goals first | assumption | bv_omega
    · dsimp only
      have by' : revBytesNat 4 ad.keypair<4294967296 := rev_bound _ _
      simp only [Nat.mod_eq_of_lt by',
        Nat.mod_eq_of_lt (show 16777216*i<4294967296 by omega)]
      try rfl

end Sha.Keys
end HarnessX86.Process
