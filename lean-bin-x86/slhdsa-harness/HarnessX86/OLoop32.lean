import HarnessX86.OLatch32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace Sha.Stream.S32
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA256 (Word compress blockAt)
open Digest.D32 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

theorem one (e : Room sp a len s.mem)
    (pc : s.rip=BitVec.ofNat 64 (header pad)) (g : regs pad s sp a len (64*i) (run v xs i))
    (src : outBytes s.mem a len=xs) (sz : len<2^32) (ok : 64*i+64≤len) :
    ReachesRet image (BitVec.ofNat 64 (testPC pad (64*i) len)) s fun u =>
      regs pad u sp a len (64*(i+1)) (run v xs (i+1)) ∧ MemFrame s.mem u.mem (area sp) := by
  have lo := e.lo
  have hs := e.hi
  have ap := e.apart
  refine chain (request pad s sp a len _ _ pc g ok sz hs (by omega) (e.get (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,r,mt⟩
  let y := {s with mem:=setup pad s.mem sp (64*i) (run v xs i)}
  obtain ⟨f,fix0,h⟩ := setup_ok g (by omega)
  have fm : MemFrame s.mem y.mem (area sp) := f.mono (by cases pad <;> simp [area,before] <;> intros <;> omega)
  have ey := e.pass fm
  refine chain (call32 y t sp (sp+104) a (64*i) len (back pad) tp t4 t7 t6 t2 t1 mt lo
    (by omega) (by cases pad <;> decide) hs e.end0 ok (by omega) (by omega)
    (ey.get (by omega) (by omega)) (ey.get (by omega) (by omega))
    (accessible_mono _ ey.rd (by omega) (by omega)) ey.const) ?_
  rintro u up ⟨u4,_,gu,fu,b⟩
  obtain ⟨fix1,h1⟩ := h.pass fix0 fu
  have k := fm.trans fu (rs'':=area sp) (by simp [area];intros;omega)
  have eu := e.pass k
  refine chain (readBack pad u sp _ _ up u4 hs (eu.get (by omega) (by omega)) (r.pass gu) h1) ?_
  rintro w wp ⟨w4,wi,wv,wr,mw⟩
  obtain ⟨fw,fix2,st⟩ := copyOut_ok fix1 h1
  rw [← mw] at fw fix2 st
  have kw := k.trans fw (rs'':=area sp) (by cases pad <;> simp [area,after] <;> intros <;> omega)
  have ew := e.pass kw
  have bw : Bank w.mem (sp+104) (Spec.SHA256.schedule (blockAt xs i)) := by
    rw [atBlock _ _ _ i _ ok,bytes_frame fm _ _ (by simp [area];omega),src] at b
    exact b.pass fw (by cases pad <;> simp [after])
  refine chain ((rounds_ok pad).correct (p:=sp+104) (by cases pad <;> rfl) hs wp w4 wi wv
    (accessible_read_of_write _ (ew.get (by omega) (by omega))) ew.const.rom bw) ?_
  rintro a' ap' ⟨a4,_,ga,ma,mir,av⟩
  refine (latch pad a' sp a len _ _ _ ap' a4 hs (by rw [ma];exact ew.get (by omega) (by omega))
    av mir (wr.pass ga) (by rw [ma];exact st) (by rw [ma];exact fix2) ok sz).mono ?_
  rintro b' ⟨bg,fb⟩
  rw [ma] at fb
  rw [Digest.D32.succ,W32.feed_spec,Nat.mul_succ 64]
  exact ⟨bg,kw.trans fb (fun _ _ o => ⟨o,o⟩)⟩

theorem blocks (k : Nat) (hk : 0<k) (e : Room sp a len s.mem)
    (pc : s.rip=BitVec.ofNat 64 (header pad)) (g : regs pad s sp a len (64*i) (run v xs i))
    (src : outBytes s.mem a len=xs)
    (sz : len<2^32) (eq : i+k=len/64) (endEq : pad=true → len%64=0) :
    ReachesRet image (BitVec.ofNat 64 (lastPC pad)) s fun u =>
      regs pad u sp a len (64*(len/64)) (run v xs (len/64)) ∧ MemFrame s.mem u.mem (area sp) := by
  induction k generalizing i s with
  | zero => omega
  | succ k ih =>
    refine chain (one e pc g src sz (by omega)) ?_
    rintro t tp ⟨ct,ft⟩
    unfold testPC at tp
    by_cases last : k=0
    · have ht : ¬64*i+(if pad then 65 else 128)≤len := by
        cases pad
        · simp;omega
        · have := endEq rfl;simp;omega
      rw [ite_eq_right ht] at tp
      rw [show len/64=i+1 by omega]
      exact ReachesRet.done tp ⟨ct,ft⟩
    · rw [ite_eq_left (by split <;> omega)] at tp
      have val : outBytes t.mem a len=xs :=
        (bytes_frame ft _ _ (by have := e.apart;simp [area];omega)).trans src
      refine (ih (i:=i+1) (by omega) (e.pass ft) tp ct val (by omega)).mono ?_
      rintro u ⟨cu,fu⟩
      exact ⟨cu,ft.trans fu (fun _ _ o => ⟨o,o⟩)⟩

theorem allBlocks (e : Room sp a len s.mem)
    (pc : s.rip=BitVec.ofNat 64 (header pad)) (g : regs pad s sp a len 0 v)
    (src : outBytes s.mem a len=xs)
    (sz : len<2^32) (enough : 64≤len) (endEq : pad=true → len%64=0) :
    ReachesRet image (BitVec.ofNat 64 (lastPC pad)) s fun u =>
      regs pad u sp a len (64*(len/64)) (run v xs (len/64)) ∧ MemFrame s.mem u.mem (area sp) :=
  blocks (i:=0) (v:=v) (xs:=xs) (len/64) (by omega) e pc
    (by rw [Digest.D32.nilRun];exact g) src sz (Nat.zero_add _) endEq


end Sha.Stream.S32
end HarnessX86.Process
