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

theorem request32 : Request short := by
  intro s t0 z pc reg slot hi hn lo top hw
  simp [front,live,savedT,srcSlot,Kind.d,short] at pc reg slot top hw ⊢
  obtain ⟨h4,⟨sv,h2,h8,h9⟩,h1,h11⟩ := reg
  janus64_run until [0x208a00]
  simp [Method.args,mid,partM,savedT,Job.endPtr,setRegF,saved,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15]
  all_goals repeat' apply And.intro
  all_goals first | rfl | (bv_omega;done) | skip

theorem copy32 : Copy short := by
  intro s t0 z ptr pc h4 r v a b hp lo hi hw got
  simp [mid,midMem,savedT,Kind.d,Nat.add_assoc,short] at pc r v a b hi hw ⊢
  obtain ⟨p0,k0⟩ := v
  obtain ⟨ga,gv⟩ := got
  janus64_run until [0x205990]
  simp [secondRegs,secondM,mid,savedT,setRegF,saved,r.r3,r.r5,r.r12,r.r13,r.r14,r.r15]
  all_goals repeat' apply And.intro
  all_goals first | rfl | (bv_omega;done) | skip

theorem close32 : Close short := by
  intro s t0 z ptr cap pc h4 r v b g hc hn hi hw
  simp [secondRegs,mid,midMem,secondMem,backup,savedT,Kind.d,Kind.pre,short] at pc r v b g hc hi hw ⊢
  have k0 := v.2
  obtain ⟨p0,i0⟩ := b
  obtain ⟨_,h2,h8,h9⟩ := g
  have b8 : (t0.regs 8).toNat<2^32 := h8 ▸ (show s.mem.readLE (z.sp+12) 4<2^32 from readLE_lt _ _ _)
  have b9 : (t0.regs 9).toNat<2^32 := h9 ▸ (show s.mem.readLE (z.sp+8) 4<2^32 from readLE_lt _ _ _)
  janus64_run until [0x20bce1]
  simp [Have,live,savedT,setRegF,h4,saved,r.r3,r.r5,r.r12,r.r13,r.r14,r.r15]
  all_goals repeat' apply And.intro
  all_goals first | rfl | (bv_omega;done) | skip

end Sha.Tail
end HarnessX86.Process
