import HarnessX86.LBegin
import HarnessX86.LFold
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

def lengths (r : Shape) (z : Args) (m : Memory) :=
  r.n≠16 → m.readLE (z.sp+(if r.n=24 then 32 else 16)) 8=r.sigLen z

def marked (r : Shape) (z : Args) :=
  [(z.sp-3880,z.sp),(z.sp+r.buf,z.sp+r.slot)]

theorem start (h : Real r) : Start r := by
  rcases h with rfl|rfl|rfl
  · exact start16
  · exact start24
  · exact start32

theorem clear (h : Real r) (e : Env r z s.mem pk)
    (pc : s.rip=BitVec.ofNat 64 r.digit) (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (g : early r z s) :
    ReachesRet image (BitVec.ofNat 64 r.cleared) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ clearRegs r z t ∧ MemFrame s.mem t.mem (marked r z) := by
  have l := layout h
  have lo := e.lo
  have hi := e.hi
  have top : 0x227db0≤bssEnd := by decide
  have b := l.fits
  have j := l.dist
  refine chain (toSet h s z pc h4 g (by omega) (by omega) (e.wr (by omega) (by omega)) e.const.fill) ?_
  rintro t tp ⟨t4,t7,t6,t2,mem,reg⟩
  have ft : MemFrame s.mem t.mem [(z.sp-8,z.sp)] := by
    rw [mem];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  refine (memset_zero t tp (z.sp+r.buf) 4288 (z.sp-8) r.cleared t7 t6 t2 t4 (by omega)
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) (by omega) (by omega) l.cleared
    (by rw [mem,readLE_writeLE_self,Nat.mod_eq_of_lt (by have := l.cleared;omega)])
    ((ft.accessible _ _ _).trans (e.rd (by omega) (by omega)))).mono ?_
  rintro u ⟨_,u4,gu,mu⟩
  rw [Nat.sub_add_cancel (by omega)] at u4
  refine ⟨u4,clearRegs.pass h reg gu,?_⟩
  rw [mu]
  exact ft.trans (memFrame_writeLE' _ _ _ _) (by simp [marked];intros;omega)

theorem keepLen_ok (h : Real r) (hh : z.hp≤9) (bk : Book r z m) :
    let t := keepLen r z m
    MemFrame m t [(z.sp+8,z.sp+r.vec)] ∧ Book r z t ∧ lengths r z t := by
  have bound := (length_bounds (layout h) hh).2.1
  rcases h with rfl|rfl|rfl
  · exact ⟨MemFrame.refl _ _,bk,fun n => False.elim (n rfl)⟩
  all_goals
    dsimp only [keepLen]
    simp only [lengths,Shape.n,l24,l32,Keys.Variant.n,Keys.q24,Keys.q32,Portable.b24,Portable.b32,
      Nat.reduceEqDiff,ite_true,ite_false]
    refine ⟨memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega),
      bk.pass (memFrame_writeLE' _ _ _ _) ?_ ?_,fun _ => ?_⟩
    · simp [l24,l32]
    · simp [l24,l32]
    · rw [readLE_writeLE_self]; exact Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide))

theorem ready (h : Real r) (e : Env r z s.mem pk) (bk : Book r z s.mem)
    (v : ListAt r z s.mem ptr ds) (pc : s.rip=BitVec.ofNat 64 r.digit)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (g : early r z s) :
    ReachesRet image (BitVec.ofNat 64 r.start) s fun t =>
      loading r z t 0 ∧ Book r z t.mem ∧ lengths r z t.mem ∧ ListAt r z t.mem ptr ds ∧
      MemFrame s.mem t.mem (work r z) := by
  have l := layout h
  have lo := e.lo
  have hi := e.hi
  have fr := l.dist
  have vb : r.vec+24=r.buf := rfl
  have b := l.fits
  have c := l.apart
  have d := v.hi
  have top := bounds.2.2
  refine chain (clear h e pc h4 g) ?_
  rintro t tp ⟨t4,reg,ft⟩
  have st := ft.mono (rs' := work r z) (by simp [marked,work];intros;omega)
  have et := e.keep l st
  have bt := bk.pass ft (by simp [marked];omega) (by simp [marked];omega)
  refine (start h t z tp t4 reg e.height.2 e.tree e.layer e.kp hi (et.wr (by omega) (by omega)) et.ly).mono ?_
  rintro u ⟨rgs,mu⟩
  have f := keepLen_ok h e.height.2 bt
  dsimp only at f
  rw [← mu] at f
  obtain ⟨fu,bu,lu⟩ := f
  exact ⟨rgs,bu,lu,(v.pass ft (by simp [marked];omega) (by simp [marked];omega)).pass fu
    (by simp) (by simp;omega),st.trans fu (by simp [work];intros;omega)⟩

end Sha.Recover
end HarnessX86.Process
