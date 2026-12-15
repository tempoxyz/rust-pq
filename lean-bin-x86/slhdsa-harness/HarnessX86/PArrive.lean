import HarnessX86.PLaunch
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

theorem short_word (b : Span) (p : Nat) : b.get p 2<256^4 := by
  have := b.bound2 p
  omega

theorem packMod (n : Nat) : pack4 n%256^16=pack4 n := Nat.mod_eq_of_lt (pack_lt n)
theorem revMod (n : Nat) : revBytesNat 4 n%256^4=revBytesNat 4 n := Nat.mod_eq_of_lt (rev_bound 4 n)
theorem shortMod (x : Span) (p : Nat) : x.get p 2%256^4=x.get p 2 := Nat.mod_eq_of_lt (short_word _ _)

theorem arrived16 (s : State) (z : Batch) (j start stop : Nat) (q : picked16 z s j start stop)
    (_hj : j<128) (_hd : z.atBlock j<2^47) :
    MemFrame s.mem (start16 s.mem z j) (b16.scratch z.sp) ∧
    Tracker b16 z (start16 s.mem z j) j ∧
    Fixed b16 (start16 s.mem z j) z.sp (rawBlock s.mem z j) stop := by
  obtain ⟨_,_,_,_,p4,_,_,_,_,_,_,p11,p12,p13,p14⟩ := q
  simp (config := {decide := true}) only [Fixed,Tracker,Code.pos,b16,fixed16,ite_true,ite_false,start16]
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · iterate 5 apply memFrame_write_in _ _ _ _ (by
      simp [Code.scratch,Code.low,Code.high,Code.lock,Code.acc,Code.target,rd20a7e0] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,packMod,shortMod,revMod,
      p13,p14,p12]


theorem arrived24 (s : State) (z : Batch) (j start stop : Nat) (q : picked24 z s j start stop)
    (hj : j<128) (hd : z.atBlock j<2^47) :
    MemFrame s.mem (start24 s.mem z j) (b24.scratch z.sp) ∧
    Tracker b24 z (start24 s.mem z j) j ∧
    Fixed b24 (start24 s.mem z j) z.sp (rawBlock s.mem z j) stop := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,p13⟩ := q
  simp (config := {decide := true}) only [Fixed,Tracker,Code.pos,b24,fixed24,ite_true,ite_false,start24]
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · iterate 5 apply memFrame_write_in _ _ _ _ (by
      simp [Code.scratch,Code.low,Code.high,Code.lock,Code.acc,Code.target,rd210bc0] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,packMod,shortMod,
      Nat.mod_eq_of_lt (show j<256^8 by omega),Nat.mod_eq_of_lt (show z.atBlock j<256^8 by omega),p13]


theorem arrived32 (s : State) (z : Batch) (j start stop : Nat) (q : picked32 z s j start stop)
    (_hj : j<128) (hd : z.atBlock j<2^47) :
    MemFrame s.mem (start32 s.mem z j) (b32.scratch z.sp) ∧
    Tracker b32 z (start32 s.mem z j) j ∧
    Fixed b32 (start32 s.mem z j) z.sp (rawBlock s.mem z j) stop := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p15,p16⟩ := q
  simp (config := {decide := true}) only [Fixed,Tracker,Code.pos,b32,fixed32,ite_false,start32]
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · iterate 5 apply memFrame_write_in _ _ _ _ (by
      simp [Code.scratch,Code.low,Code.high,Code.lock,Code.acc,Code.target,rd217350] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,packMod,shortMod,revMod,
      p16,Nat.mod_eq_of_lt (show z.atBlock j<256^8 by omega),p15]

end Sha.Portable
end HarnessX86.Process
