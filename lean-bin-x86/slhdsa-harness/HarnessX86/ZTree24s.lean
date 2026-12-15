import HarnessX86.ZCut
import HarnessX86.VShort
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

theorem treeRead24s : TreeField z24 14 17 63 9 39 30 7 := by
  intro s sp ptr par out pc h4 hp ho lo hi wr up rd th hgt ta tk src len cap ok
  simp [Nat.add_assoc] at ho hi wr src len
  have r0 : sp-16+864=sp+848 := by omega
  have r1 : sp-16+872=sp+856 := by omega
  have r2 : sp-16+72=sp+56 := by omega
  have r3 : sp-16+88=sp+72 := by omega
  have r4 : sp-16+120=sp+104 := by omega
  have r5 : sp-16+24=sp+8 := by omega
  janus64_run [r0,r1,r2,r3,r4,r5] until [0x21cf34,0x21ded0]
  all_goals try apply ReachesRet.done rfl
  all_goals
    simp only [ofNat_readLE_one]
    simp only [unbyteShift]
    simp [midway,retain,cutMem,setRegF]
    repeat' apply And.intro
    · bv_omega
    rw [nextByte _ _ 6,nextByte _ _ 5,nextByte _ _ 4,nextByte _ _ 3,nextByte _ _ 2,nextByte _ _ 1,nextByte _ _ 0]
    simp only [firstByte,byte,BitVec.shiftLeft_or_distrib,← BitVec.shiftLeft_add,Nat.reduceAdd]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    exact Verify.frontThree _ _ _ _

end PrfMsg
end HarnessX86.Process
