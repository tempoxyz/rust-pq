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

theorem treeRead32f : TreeField v32 9 35 68 4 49 40 8 := by
  rintro s sp ptr par w fs pc h4 ⟨hp,hw,hf,ha⟩ lo hi wr up rd th p8 p4 kt src len cap ok
  simp only [V.frame,Nat.add_assoc,Nat.reduceAdd] at hp hw ha hi wr p8 p4 kt src len
  have r0 : sp-16+88=sp+72 := by omega
  have r1 : sp-16+96=sp+80 := by omega
  have r2 : sp-16+216=sp+200 := by omega
  have r3 : sp-16+224=sp+208 := by omega
  have r4 : sp-16+80=sp+64 := by omega
  have r5 : sp-16+120=sp+104 := by omega
  janus64_run [r0,r1,r2,r3,r4,r5] until [0x2250a4,0x2254ff]
  all_goals
    simp only [ofNat_readLE_one]
    simp only [unbyteShift]
    simp [middle,latch,V.nbReg,cutMem,V.dp,setRegF,hw,hf,ha]
    repeat' apply And.intro
    · bv_omega
    rw [nextByte _ _ 7,nextByte _ _ 6,nextByte _ _ 5,nextByte _ _ 4,nextByte _ _ 3,nextByte _ _ 2,nextByte _ _ 1,nextByte _ _ 0]
    simp only [firstByte,byte,BitVec.shiftLeft_or_distrib,← BitVec.shiftLeft_add,Nat.reduceAdd]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    all_goals ac_rfl

end Verify
end HarnessX86.Process
