import HarnessX86.OByte
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

theorem byte32M : Byte short false := by
  intro s t0 z ptr cap n pc reg hv bk mark hn ht le hi hw np wd
  simp [afterPC,Have,live,savedT,Kind.d,Kind.pre,backup,tally,subtotal,short,
    Nat.add_assoc] at pc reg hv bk mark hi hw
  obtain ⟨h4,h10,⟨sv,h2,h8,h9⟩,h1⟩ := reg
  have pv := bk.1
  change ReachesRet image (BitVec.ofNat 64 (if (n+1)%64=56 then 0x20ba2b else 0x20bc02)) s _
  janus64_run until [0x20ba2b,0x20bc02]
  all_goals
    simp only [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_and,Nat.reducePow,Nat.reduceMod,mask6] at hbr
    split <;> first | apply ReachesRet.done rfl | omega
    simp [written,marked,live,extraRegs,savedT,saved,setRegF,store,Kind.d,short,Job.sum,Nat.add_assoc,
      h4,h2,h8,h9,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15]
    all_goals repeat' apply And.intro
    all_goals first | assumption | (bv_omega;done) | skip

theorem byte32Z : Byte short true := by
  intro s t0 z ptr cap n pc reg hv bk mark hn ht le hi hw np wd
  simp [afterPC,Have,marked,live,extraRegs,savedT,Kind.d,Kind.pre,backup,tally,subtotal,short,
    Nat.add_assoc] at pc reg hv bk mark hi hw
  obtain ⟨h4,h10,⟨⟨sv,h2,h8,h9⟩,h6⟩,h0⟩ := reg
  change ReachesRet image (BitVec.ofNat 64 (if (n+1)%64=56 then 0x20ba2b else 0x20bc31)) s _
  janus64_run until [0x20ba2b,0x20bc31]
  all_goals
    simp only [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_and,Nat.reducePow,Nat.reduceMod,mask6] at hbr
    split <;> first | apply ReachesRet.done rfl | omega
    simp [written,marked,live,extraRegs,savedT,saved,setRegF,store,Kind.d,short,Job.sum,Nat.add_assoc,
      h4,h2,h8,h9,h0,h6,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15]
    all_goals repeat' apply And.intro
    all_goals first | assumption | (bv_omega;done) | skip

end Sha.Tail
end HarnessX86.Process
