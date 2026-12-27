import HarnessX86.VParse
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

theorem leafRead32s : LeafField v32 14 22 64 8 47 39 7 1 := by
  rintro s sp ptr w fs T pc ⟨h4,⟨hw,hf,ha,ht⟩,hold,nbr,cl,x6,x7,x9,x10⟩ bt hi wr p8 p4 src cap ok
  simp [V.nbReg,V.frame,V.dp] at hw ha hold nbr hi wr p8 p4 src cl x6 x7 x10
  janus64_run until [0x225183,0x2254ff]
  all_goals
    simp [latch,setRegF,V.keepHp,hw,hf,ha]
    repeat' apply And.intro
    · rw [nextByte _ _ 0]
      simp [byte,Nat.add_comm,Nat.add_left_comm,firstByte]
      all_goals ac_rfl
    · exact maskTrim T 56 bt (by decide)

end Verify
end HarnessX86.Process
