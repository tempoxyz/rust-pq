import HarnessX86.OLatch64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 450000
set_option maxRecDepth 16000

namespace Sha.Stream.S64
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

theorem one (e : Room sp a len s.mem)
    (pc : s.rip=BitVec.ofNat 64 (header pad)) (g : regs pad s sp a len (128*i))
    (b : Bank s.mem (sp+64) (run v xs i)) (hv : v.length=8) (src : outBytes s.mem a len=xs)
    (sz : len<2^32) (ok : 128*i+128≤len) :
    ReachesRet image (BitVec.ofNat 64 (testPC pad (128*i) len)) s fun u =>
      carry pad u sp a len (128*(i+1)) ∧ MemFrame s.mem u.mem (area sp) ∧
      Bank u.mem (sp+64) (run v xs (i+1)) := by
  have lo := e.lo
  have hs := e.hi
  have sep := e.apart
  refine chain (jumps_ok pad s sp a len _ pc g (by omega) hs (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,t8,mt,rel⟩
  refine chain (call64 s t sp sp (sp+64) a (128*i) len (back pad) tp t4 t7 t6 t2 t1 t8 mt
    lo (by omega) (by cases pad <;> decide) (by omega) hs e.end0 ok (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.wr (by omega) (by omega))
    (accessible_read_of_write _ (e.wr (by omega) (by omega)))
    (accessible_mono _ e.rd (by omega) (by omega)) e.const b (run_len _ _ _ hv)) ?_
  rintro u up ⟨u4,gu,fu,bu⟩
  rw [atBlock _ _ _ i _ ok,src] at bu
  have bb : Bank u.mem sp (run v xs (i+1)) := by rw [Digest.D64.succ];exact bu
  refine (latch pad u sp a len _ up u4 (rel.pass gu) ok sz e.al e.hi
    ((fu.accessible _ _ _).trans (e.wr (by omega) (by omega)))).mono ?_
  rintro w ⟨c,mw⟩
  obtain ⟨fw,bw⟩ := swap u.mem u.mem sp sp bb (run_len _ _ _ hv)
  rw [← mw] at fw bw
  rw [Nat.mul_succ]
  exact ⟨c,fu.trans fw (by simp [area];intros;omega),bw⟩

theorem blocks (k : Nat) (hk : 0<k) (e : Room sp a len s.mem)
    (pc : s.rip=BitVec.ofNat 64 (header pad)) (g : regs pad s sp a len (128*i))
    (b : Bank s.mem (sp+64) (run v xs i)) (hv : v.length=8) (src : outBytes s.mem a len=xs)
    (sz : len<2^32) (eq : i+k=len/128) (endEq : pad=true → len%128=0) :
    ReachesRet image (BitVec.ofNat 64 (lastPC pad)) s fun u =>
      carry pad u sp a len (128*(len/128)) ∧ MemFrame s.mem u.mem (area sp) ∧
      Bank u.mem (sp+64) (run v xs (len/128)) := by
  induction k generalizing i s with
  | zero => omega
  | succ k ih =>
    refine chain (one e pc g b hv src sz (by omega)) ?_
    rintro t tp ⟨ct,ft,bt⟩
    unfold testPC at tp
    by_cases last : k=0
    · have ht : ¬128*i+(if pad then 129 else 256)≤len := by
        cases pad
        · simp;omega
        · have := endEq rfl;simp;omega
      rw [ite_eq_right ht] at tp
      rw [show len/128=i+1 by omega]
      exact ReachesRet.done tp ⟨ct,ft,bt⟩
    · rw [ite_eq_left (by split <;> omega)] at tp
      have val : outBytes t.mem a len=xs :=
        (bytes_frame ft _ _ (by have := e.apart;simp [area];omega)).trans src
      refine (ih (i:=i+1) (by omega) (e.pass ft) tp ct.1 bt val (by omega)).mono ?_
      rintro u ⟨cu,fu,bu⟩
      exact ⟨cu,ft.trans fu (fun _ _ o => ⟨o,o⟩),bu⟩

theorem allBlocks (e : Room sp a len s.mem)
    (pc : s.rip=BitVec.ofNat 64 (header pad)) (g : regs pad s sp a len 0)
    (b : Bank s.mem (sp+64) v) (hv : v.length=8) (src : outBytes s.mem a len=xs)
    (sz : len<2^32) (enough : 128≤len) (endEq : pad=true → len%128=0) :
    ReachesRet image (BitVec.ofNat 64 (lastPC pad)) s fun u =>
      carry pad u sp a len (128*(len/128)) ∧ MemFrame s.mem u.mem (area sp) ∧
      Bank u.mem (sp+64) (run v xs (len/128)) :=
  blocks (i:=0) (v:=v) (xs:=xs) (len/128) (by omega) e pc g
    (by rw [Digest.D64.nilRun];exact b) hv src sz (Nat.zero_add _) endEq

end Sha.Stream.S64
end HarnessX86.Process
