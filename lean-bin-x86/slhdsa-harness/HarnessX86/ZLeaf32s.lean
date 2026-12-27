import HarnessX86.ZCut
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}
open Verify (nextByte firstByte unbyteShift byte maskTrim)

theorem leafRead32s : LeafField z32 14 22 64 8 47 39 7 1 := by
  rintro s sp ptr out T pc ⟨h4,⟨hr,ho⟩,ht,h0,h1,h2,h6,h7,h8⟩ bt hi wr p8 p4 src cap ok
  simp at hr ho hi wr p8 p4 src h1 h2 h6 h8
  janus64_run until [0x220913,0x221812]
  all_goals try apply ReachesRet.done rfl
  all_goals
    simp [leafRegs,retain,setRegF,h4,hr,ho]
    repeat' apply And.intro
    · exact maskTrim T 56 bt (by decide)
    · rw [nextByte _ _ 0]
      simp [byte,Nat.add_comm,Nat.add_left_comm,firstByte]
      all_goals ac_rfl

end PrfMsg
end HarnessX86.Process
