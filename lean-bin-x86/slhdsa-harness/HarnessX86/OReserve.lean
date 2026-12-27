import HarnessX86.OCount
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

theorem reserve32 : Reserve short := by
  intro s t0 z n pc r ht lo hi hw
  simp [countRegs,live32,Kind.d,short] at pc r hi hw ⊢
  obtain ⟨h4,h10,h2,sv,h8,h9⟩ := r
  janus64_run until [0x208a00]
  simp [Method.args,spillTotal,retained,saved,setRegF,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15]
  all_goals repeat' first | assumption | constructor | bv_omega

theorem restore32 : Restore short := by
  intro s t0 z n pc h4 r b hl hi hw
  simp [retained,Kind.d,Nat.add_assoc,short] at pc r b hl hi hw ⊢
  obtain ⟨h2,h8,h9⟩ := b
  have b8 : (t0.regs 8).toNat<2^32 := h8 ▸ (show s.mem.readLE (z.sp+12) 4<2^32 from readLE_lt _ _ _)
  have b9 : (t0.regs 9).toNat<2^32 := h9 ▸ (show s.mem.readLE (z.sp+8) 4<2^32 from readLE_lt _ _ _)
  janus64_run until [0x20ba58]
  simp [countRegs,live32,setRegF,h4,saved,r.r3,r.r5,r.r12,r.r13,r.r14,r.r15]
  all_goals repeat' first | assumption | constructor | bv_omega

theorem reserve64 : Reserve long := by
  intro s t0 z n pc r ht lo hi hw
  simp [countRegs,live32,Kind.d,long] at pc r hi hw ⊢
  obtain ⟨h4,h12,h14⟩ := r
  janus64_run until [0x208a00]
  simp [Method.args,spillTotal,retained,setRegF,h14]
  all_goals repeat' first | assumption | constructor | bv_omega

theorem restore64 : Restore long := by
  intro s t0 z n pc h4 r b hl hi hw
  simp [retained,Kind.d,long] at pc r b hl hi hw ⊢

  janus64_run until [0x211d27]
  simp [countRegs,live32,setRegF,h4,r]
  all_goals repeat' first | assumption | constructor | bv_omega

end Sha.Tail
end HarnessX86.Process
