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

theorem growCall32M : GrowCall short false := by
  intro s t0 z n pc h4 hN r g hn lo hi hw
  simp [growPC,savedT,extraRegs,short] at pc hN r g hi hw
  janus64_run until [0x205b90]
  simp [Aux,beforeGrow,resumePC,Kind.d,short,savedT,extraRegs,setRegF,hN]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem growCall32Z : GrowCall short true := by
  intro s t0 z n pc h4 hN r g hn lo hi hw
  simp [growPC,savedT,extraRegs,short] at pc hN r g hi hw
  janus64_run until [0x205b90]
  simp [Aux,beforeGrow,resumePC,Kind.d,short,savedT,extraRegs,setRegF,hN]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem growCall64M : GrowCall long false := by
  intro s t0 z n pc h4 hN r g hn lo hi hw
  simp [growPC,savedT,extraRegs,subtotal,long] at pc hN r g hi hw
  janus64_run until [0x205b90]
  simp [Aux,beforeGrow,resumePC,Kind.d,long,savedT,extraRegs,subtotal,setRegF,hN]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem growCall64Z : GrowCall long true := by
  intro s t0 z n pc h4 hN r g hn lo hi hw
  simp [growPC,savedT,extraRegs,subtotal,long] at pc hN r g hi hw
  obtain ⟨h13,h5⟩ := g
  janus64_run until [0x205b90]
  simp [Aux,beforeGrow,resumePC,Kind.d,long,savedT,extraRegs,subtotal,setRegF,hN]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

end Sha.Tail
end HarnessX86.Process
