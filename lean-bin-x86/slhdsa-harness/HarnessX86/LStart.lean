import HarnessX86.LInit16
import HarnessX86.LInit24
import HarnessX86.LInit32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}
variable {j0 idx h : Nat}

theorem into (h : Real r) : Into r := by
  rcases h with rfl|rfl|rfl
  · exact into16
  · exact into24
  · exact into32

theorem init_ok (h : Real r) (b : Saved r z m) (hh : z.hp≤9) :
    MemFrame m (initMem r z m) (work r z) ∧ pathBook r z (initMem r z m) := by
  have d := b.book.dst
  rcases h with rfl|rfl|rfl
  · exact ⟨MemFrame.refl _ _,d,fun n => False.elim (n rfl)⟩
  · have a := b.tr (by decide)
    have b0 := b.len (by decide)
    simp [initMem,pathBook,Shape.n,Shape.sigLen,Shape.l,l24,Keys.q24,Keys.Variant.n,Keys.Variant.l,
      Portable.b24] at a d b0 ⊢
    refine ⟨memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp [work,Shape.slot];intros;omega),?_⟩
    simp (disch:=omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,a,d,b0,
      Nat.mod_eq_of_lt (show z.hp*24<256^8 by omega)]
    simp
  · have a := b.tr (by decide)
    simp [initMem,pathBook,Shape.n,l32,Keys.q32,Keys.Variant.n,Portable.b32] at a d ⊢
    constructor
    · iterate 2 apply memFrame_write_in _ _ _ _ (by simp [work,Shape.slot];intros;omega)
      exact MemFrame.refl _ _
    simp (disch:=omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,a,d,
      Nat.mod_eq_of_lt (show z.hp*32<256^8 by omega)]
    simp

theorem launch (h : Real r) (e : Env r z s.mem pk) (pc : s.rip=BitVec.ofNat 64 r.climb)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (v : held r z s) (b : Saved r z s.mem) :
    ReachesRet image (BitVec.ofNat 64 r.body) s fun t =>
      pathRegs r z t 0 z.kp ∧ node r z.sp t=outBytes s.mem (z.sp+r.node) r.n ∧
      MemFrame s.mem t.mem (work r z) ∧ pathBook r z t.mem := by
  have l := layout h
  have fr := l.dist
  have hi := e.hi
  have fits := l.fits
  refine (into h s z pc h4 v e.height.1 e.height.2 (by omega) (e.wr (by omega) (by omega))
    b.book.ht b.len).mono ?_
  rintro t ⟨r0,cur,mt⟩
  rw [mt]
  exact ⟨r0,cur,init_ok h b e.height.2⟩

end Sha.Recover
end HarnessX86.Process
