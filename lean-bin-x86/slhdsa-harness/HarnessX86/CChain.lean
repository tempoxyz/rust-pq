import HarnessX86.CStep
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def value (p : Spec.Params) (z : Args) (x seed : Bytes) (i j : Nat) :=
  Spec.chain p x 0 j seed {z.forW.addr with word2 := i}

theorem more (fam : p.family=.shake) (w : p.n=r.n)
    (pk0 : outBytes m (z.sp+r.v.pk) r.n=pk)
    (prev : outBytes m (z.sp+r.x) r.n = value p z xs pk i j) :
    Spec.shake256 (message r z i j m) r.n = value p z xs pk i (j+1) := by
  rw [message,pre,pk0,prev]
  simp only [value,Spec.chain,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
    Spec.F,fam,w,W.messageAddr,Nat.zero_add]

theorem Code.run (h : Code r) (fam : p.family=.shake) (w : p.n=r.n)
    (hi : i<256) (hd : d<16) (ht : z.tree<2^64) (fuel : Nat)
    (e : SignF.Space r.v z.sp s.mem) (c : Core r z s i j)
    (pc : s.rip = BitVec.ofNat 64 r.body) (b : Fields r z s.mem d)
    (pk0 : outBytes s.mem (z.sp+r.v.pk) r.n=pk)
    (prev : outBytes s.mem (z.sp+r.x) r.n = value p z xs pk i j) (left : j+fuel+1=d) :
    ReachesRet image (BitVec.ofNat 64 r.done) s fun t =>
      kept s t ∧ Core r z t i d ∧ MemFrame s.mem t.mem (work r z.sp) ∧ outBytes t.mem (z.sp+r.x) r.n = value p z xs pk i d := by
  induction fuel generalizing s j with
  | zero =>
    have a := h.step e c pc hi (by omega) hd ht b
    rw [more fam w pk0 prev,show j+1=d by omega,ite_eq_left rfl] at a
    exact a
  | succ k ih =>
    have a := h.step e c pc hi (by omega) hd ht b
    rw [more fam w pk0 prev,ite_eq_right (by omega : j+1≠d)] at a
    refine bind a ?_
    rintro t tp rt ⟨kt,ct,ft,vt⟩
    refine (ih (spacePass e ft rt) ct tp (b.pass h.layout ft)
      ((bytes_frame ft _ _ (h.layout.outside _).1).trans pk0) vt (by omega)).mono ?_
    rintro u ⟨ku,cu,fu,vu⟩
    exact ⟨kt.trans ku,cu,ft.trans fu (fun _ _ o => ⟨o,o⟩),vu⟩

end SignChain
end HarnessX86.Process
