import HarnessX86.ORequest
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

theorem request64 : Request long := by
  intro s t0 z pc reg slot hi hn lo top hw
  simp [front,live,savedT,srcSlot,Kind.d,long] at pc reg slot top hw ⊢
  obtain ⟨h4,⟨h14,h3⟩,h5,h13⟩ := reg
  janus64_run until [0x208a00]
  simp [Method.args,mid,partM,savedT,Job.endPtr,setRegF,h14,h3,h5]
  all_goals repeat' apply And.intro
  all_goals first | rfl | (bv_omega;done) | skip

theorem copy64 : Copy long := by
  intro s t0 z ptr pc h4 r v a b hp lo hi hw got
  simp [mid,midMem,savedT,Kind.d,long] at pc r v a b hi hw ⊢
  obtain ⟨⟨h14,h3⟩,h13,h5⟩ := r
  obtain ⟨ga,gv⟩ := got
  janus64_run until [0x205990]
  simp [secondRegs,secondM,mid,savedT,setRegF,h14,h3,h13,h5]
  all_goals repeat' apply And.intro
  all_goals first | rfl | (bv_omega;done) | skip

theorem close64 : Close long := by
  intro s t0 z ptr cap pc h4 r v b g hc hn hi hw
  simp [secondRegs,mid,midMem,secondMem,backup,savedT,Kind.d,Kind.pre,long] at pc r v b g hc hi hw ⊢
  obtain ⟨⟨⟨h14,h3⟩,h13,h5⟩,h15,h12⟩ := r
  janus64_run until [0x211ea5]
  simp [Have,live,savedT,setRegF,h4,h14,h3,h15]
  all_goals repeat' apply And.intro
  all_goals first | rfl | (bv_omega;done) | skip

end Sha.Tail
end HarnessX86.Process
