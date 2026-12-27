import HarnessX86.MGConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Scratch
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

def scatter (wide : Bool) (m : Memory) (d a : Nat) :=
  let u := if wide then
    let m1 := m.writeLE (d+48) 16 (m.readLE (a+48) 16)
    m1.writeLE (d+32) 16 (m.readLE (a+32) 16)
    else m
  let u := u.writeLE (d+16) 16 (m.readLE (a+16) 16)
  u.writeLE d 16 (m.readLE a 16)

theorem scatter_ok (wide : Bool) (m : Memory) (d a : Nat) :
    MemFrame m (scatter wide m d a) [(d,d+width wide)] ∧
      outBytes (scatter wide m d a) d (width wide)=outBytes m a (width wide) := by
  cases wide
  · simp only [scatter,Stream.width,Bool.false_eq_true,ite_false]
    constructor
    · iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
    rw [out_join _ _ 16 16,out_join m a 16 16]
    simp (disch:=omega) only [out_stable,out_store,out_read]
  · simp only [scatter,Stream.width,ite_true]
    constructor
    · iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
    rw [out_join _ _ 48 16,out_join _ _ 32 16,out_join _ _ 16 16,
      out_join m a 48 16,out_join m a 32 16,out_join m a 16 16]
    simp (disch:=omega) only [out_stable,out_store,out_read]


end Sha.Scratch
end HarnessX86.Process
