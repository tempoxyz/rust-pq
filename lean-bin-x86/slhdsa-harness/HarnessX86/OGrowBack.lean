import HarnessX86.OGrow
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

theorem growBack32M : GrowBack short false := by
  intro s t0 z n ptr cap pc h4 r b g hx hd hp hi hw
  simp [resumePC,afterPC,Kind.d,short,Aux,backup,tally,savedT,extraRegs,Kind.pre,subtotal] at pc r b g hx hd hp hi hw ⊢
  obtain ⟨_,h2,h8,h9⟩ := b
  have b8 : (t0.regs 8).toNat<2^32 := h8 ▸ (show s.mem.readLE (z.sp+12) 4<2^32 from readLE_lt _ _ _)
  have b9 : (t0.regs 9).toNat<2^32 := h9 ▸ (show s.mem.readLE (z.sp+8) 4<2^32 from readLE_lt _ _ _)
  janus64_run until [0x20ba05]
  simp [Have,live,savedT,setRegF,h4]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem growBack32Z : GrowBack short true := by
  intro s t0 z n ptr cap pc h4 r b g hx hd hp hi hw
  simp [resumePC,afterPC,Kind.d,short,Aux,backup,tally,savedT,extraRegs,Kind.pre,subtotal] at pc r b g hx hd hp hi hw ⊢
  obtain ⟨_,h2,h8,h9⟩ := b
  have b8 : (t0.regs 8).toNat<2^32 := h8 ▸ (show s.mem.readLE (z.sp+12) 4<2^32 from readLE_lt _ _ _)
  have b9 : (t0.regs 9).toNat<2^32 := h9 ▸ (show s.mem.readLE (z.sp+8) 4<2^32 from readLE_lt _ _ _)
  janus64_run until [0x20bc10]
  simp [Have,marked,live,extraRegs,savedT,setRegF,h4]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem growBack64M : GrowBack long false := by
  intro s t0 z n ptr cap pc h4 r b g hx hd hp hi hw
  simp [resumePC,afterPC,Kind.d,long,Aux,backup,tally,savedT,extraRegs,Kind.pre,subtotal] at pc r b g hx hd hp hi hw ⊢
  obtain ⟨⟨h14,h3⟩,h12⟩ := r
  janus64_run until [0x211ce3]
  simp [Have,live,savedT,setRegF,h4]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem growBack64Z : GrowBack long true := by
  intro s t0 z n ptr cap pc h4 r b g hx hd hp hi hw
  simp [resumePC,afterPC,Kind.d,long,Aux,backup,tally,savedT,extraRegs,Kind.pre,subtotal] at pc r b g hx hd hp hi hw ⊢
  obtain ⟨⟨h14,h3⟩,⟨h13,h5⟩,h12⟩ := r
  janus64_run until [0x211e30]
  simp [Have,marked,live,extraRegs,savedT,setRegF,h4]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

end Sha.Tail
end HarnessX86.Process
