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

theorem byte64M : Byte long false := by
  intro s t0 z ptr cap n pc reg hv bk mark hn ht le hi hw np wd
  simp [afterPC,Have,live,savedT,Kind.d,Kind.pre,backup,tally,subtotal,long] at pc reg hv bk mark hi hw
  obtain ⟨h4,h12,⟨h14,h3⟩,h15⟩ := reg
  change ReachesRet image (BitVec.ofNat 64 (if (n+1)%128=112 then 0x211d0a else 0x211e1d)) s _
  janus64_run until [0x211d0a,0x211e1d]
  all_goals
    simp only [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_and,Nat.reducePow,Nat.reduceMod,mask7] at hbr
    split <;> first | apply ReachesRet.done rfl | omega
    simp [written,marked,live,extraRegs,savedT,setRegF,store,Kind.d,long,Job.sum,h4,h14]
    all_goals repeat' apply And.intro
    all_goals first | assumption | (bv_omega;done) | skip

theorem byte64Z : Byte long true := by
  intro s t0 z ptr cap n pc reg hv bk mark hn ht le hi hw np wd
  simp [afterPC,Have,marked,live,extraRegs,savedT,Kind.d,Kind.pre,backup,tally,subtotal,long] at pc reg hv bk mark hi hw
  obtain ⟨h4,h12,⟨⟨h14,h3⟩,h5⟩,⟨h13,_⟩,h0⟩ := reg
  change ReachesRet image (BitVec.ofNat 64 (if (n+1)%128=112 then 0x211d0a else 0x211e51)) s _
  janus64_run until [0x211d0a,0x211e51]
  all_goals
    simp only [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_and,Nat.reducePow,Nat.reduceMod,mask7] at hbr
    split <;> first | apply ReachesRet.done rfl | omega
    simp [written,marked,live,extraRegs,savedT,setRegF,store,Kind.d,long,Job.sum,h4,h3,h14,h5,h0,h13]
    all_goals repeat' apply And.intro
    all_goals first | assumption | (bv_omega;done) | skip

end Sha.Tail
end HarnessX86.Process
