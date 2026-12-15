import HarnessX86.BFetch
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}

structure Bounds (q : Site) (z : Args) (m : Memory) (md : Bytes) : Prop where
  valid : Valid z
  short : z.len < 2^47
  spill : Spill q z m
  top : z.sp+q.extent ≤ 2^47
  wr : m.accessible z.sp q.extent true
  read : m.accessible z.md z.len false
  src : outBytes m z.md z.len = md

theorem Bounds.byte (h : Bounds q z m md) (hj : j < z.len) : m.bytes (z.md+j) = md[j]! := by
  rw [← h.src,getElem!_pos _ _ (by rw [out_len];exact hj)]
  exact (out_get _ _ _ _ hj).symm

theorem carry (y : BitVec 8) (t : Nat) : Digits.carry (t%2^32) y = (t*256+y.toNat)%2^32 := by
  unfold Digits.carry
  omega

theorem need (v : Valid z) (hi : i < z.k) (eq : 8*j=i*z.a+b) (lt : b < z.a) : j < z.len := by
  have h := Nat.mul_le_mul_right z.a hi
  have a := v.enough
  rw [Nat.succ_mul] at h
  omega

theorem getRun (c : Get q) (h : Bounds q z s.mem md) (hi : i < z.k)
    (t k : Nat) (hk : z.a-b ≤ k) (eq : 8*j=i*z.a+b) (bl : b < z.a)
    (pc : s.rip = BitVec.ofNat 64 q.read) (v : Reading q z s i j b (t%2^32) ptr) :
    let d := Spec.base2bFill md z.a j b t
    ReachesRet image (BitVec.ofNat 64 q.take) s fun w =>
      Full q z w i d.1 d.2.1 (d.2.2%2^32) ptr ∧ w.mem = s.mem ∧
      z.a ≤ d.2.1 ∧ d.2.1 < z.a+8 ∧ 8*d.1 = i*z.a+d.2.1 := by
  induction k generalizing s j b t with
  | zero => omega
  | succ k ih =>
    have jl := need h.valid hi eq bl
    refine chain (c s z i j b _ ptr pc v bl h.valid.a.2 jl h.valid.hi
      (accessible_mono _ h.read (by omega) (by omega))) ?_
    rintro u up ⟨vr,mu⟩
    simp only [Digits.fill_eq md z.a j b t bl]
    rw [carry,h.byte jl] at vr
    by_cases lt : b+8 < z.a
    · simp only [ite_eq_left lt] at up vr
      refine (ih (s:=u) (by rw [mu];exact h) (j:=j+1) (b:=b+8) (t*256+md[j]!.toNat)
        (by omega) (by omega) lt up vr).mono ?_
      rintro w ⟨vf,mw,ok⟩
      exact ⟨vf,mw.trans mu,ok⟩
    · simp only [ite_eq_right lt] at up vr
      simp only [Digits.fill_done _ _ _ _ _ lt]
      exact ReachesRet.done up ⟨vr,mu,by omega,by omega,by omega⟩

theorem fill (sel : Select q) (c : Get q) (h : Bounds q z s.mem md) (hi : i < z.k)
    (t : Nat) (eq : 8*j=i*z.a+b) (bb : b < 8)
    (pc : s.rip = BitVec.ofNat 64 q.head) (v : Head q z s i j b (t%2^32) ptr) :
    let d := Spec.base2bFill md z.a j b t
    ReachesRet image (BitVec.ofNat 64 q.take) s fun w =>
      Full q z w i d.1 d.2.1 (d.2.2%2^32) ptr ∧ w.mem = s.mem ∧
      z.a ≤ d.2.1 ∧ d.2.1 < z.a+8 ∧ 8*d.1 = i*z.a+d.2.1 := by
  have len := h.short
  refine chain (sel s z i j b _ ptr pc v h.spill h.top h.wr h.valid.a.2 bb len (need h.valid hi eq)) ?_
  rintro u up ⟨vr,mu⟩
  by_cases lt : b < z.a
  · simp only [ite_eq_left lt] at up vr
    refine (getRun c (s:=u) (by rw [mu];exact h) hi t z.a (by omega) eq lt up vr).mono ?_
    rintro w ⟨vf,mw,ok⟩
    exact ⟨vf,mw.trans mu,ok⟩
  · simp only [ite_eq_right lt] at up vr
    simp only [Digits.fill_done _ _ _ _ _ lt]
    exact ReachesRet.done up ⟨vr,mu,by omega,by omega,eq⟩

end BaseB
end HarnessX86.Process
