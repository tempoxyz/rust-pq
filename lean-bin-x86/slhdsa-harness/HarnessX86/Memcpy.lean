import HarnessX86.CopyLoops
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Memops

/-- Join the bulk prefix and the byte tail, including the path reached
directly when the whole request is shorter than four bytes. -/
theorem restBytes (s : State) (d a k r : Nat) (hrp : 0 < r)
    (hd : d+k+r ≤ 2^47) (ha : a+k+r ≤ 2^47) (hne : d+k+r ≤ a ∨ a+k+r ≤ d)
    (hw : s.mem.accessible (d+k) r true) (hr : s.mem.accessible (a+k) r false)
    (pc : s.rip = 0x2059e8#64) (h0 : s.regs 0 = BitVec.ofNat 64 d)
    (h6 : s.regs 6 = BitVec.ofNat 64 a) (h7 : s.regs 7 = BitVec.ofNat 64 k)
    (h1 : s.regs 1 = BitVec.ofNat 64 r) :
    ReachesRet image 0x205a01 s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧
      t.mem = copyMem s.mem (d+k) (a+k) r := by
  refine chain (trailStart s pc d a k h0 h6 h7) ?_
  rintro u pu ⟨u0,u1,u2,u6,u7,u4,su,mu⟩
  refine (bytes u _ _ _ hrp hd ha (by omega) (by rw [mu];exact hw)
    (by rw [mu];exact hr) pu u7 u6 u2 (u1.trans h1)).mono ?_
  rintro t ⟨t0,_,_,_,_,t4,st,mt⟩
  exact ⟨t0.trans u0,t4.trans u4,su.trans st,by rw [mt,mu]⟩

theorem copied (s : State) (pc : s.rip = 0x205990#64) (d a n : Nat)
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (h2 : s.regs 2 = BitVec.ofNat 64 n)
    (hd : d+n ≤ 2^47) (ha : a+n ≤ 2^47) (hne : d+n ≤ a ∨ a+n ≤ d)
    (hw : s.mem.accessible d n true) (hr : s.mem.accessible a n false) :
    ReachesRet image 0x205a01 s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = copyMem s.mem d a n := by
  by_cases hz : n = 0
  · subst n
    rw [copyZero]
    exact empty s pc h2
  by_cases hn : n < 4
  · refine chain (small s pc n h2 (by omega) hn) ?_
    rintro t pt ⟨t0,t1,t6,t7,t4,st,mt⟩
    refine (restBytes t d a 0 n (by omega) hd ha hne (by rw [mt];exact hw)
      (by rw [mt];exact hr) pt (t0.trans h7) (t6.trans h6) t7 t1).mono ?_
    rintro u ⟨u0,u4,su,mu⟩
    exact ⟨u0.trans t0,u4.trans t4,st.trans su,by rw [mu,mt];rfl⟩
  let k := 4*(n/4)
  have sum : k+n%4 = n := Nat.div_add_mod n 4
  have hk : 4*(n/4-1+1) = k := by unfold k;omega
  refine chain (large s pc n h2 (by omega) (by omega)) ?_
  rintro t pt ⟨t0,t1,t2,t6,t7,t4,st,mt⟩
  refine chain (bulk t d a k _ hk (by omega) (by omega) (by omega)
    (by rw [mt];exact accessible_mono _ hw (by omega) (by omega))
    (by rw [mt];exact accessible_mono _ hr (by omega) (by omega)) pt (t0.trans h7) (t6.trans h6) t7 t2) ?_
  rintro u pu ⟨u0,u6,_,u1,u7,u4,su,mu⟩
  have v0 : u.regs 0 = s.regs 7 := u0.trans h7.symm
  by_cases h : n%4 = 0
  · refine (trailDone u pu (by rw [u1,t1,h];rfl)).mono ?_
    rintro v ⟨r,m⟩
    refine ⟨by rw [r,v0],by rw [r,u4,t4],?_,by rw [m,mu,mt,show k=n by omega]⟩
    unfold saved;rw [r];exact st.trans su
  refine chain (trail u pu (n%4) (u1.trans t1) (by omega) (by omega)) ?_
  rintro v pv ⟨rv,mv⟩
  refine (restBytes v d a k (n%4) (by omega) (by omega) (by omega) (by omega)
    (by rw [mv,mu,mt];exact accessible_mono _ hw (by omega) (by omega))
    (by rw [mv,mu,mt];exact accessible_mono _ hr (by omega) (by omega))
    pv (by rw [rv,u0]) (by rw [rv,u6]) (by rw [rv,u7]) (by rw [rv,u1,t1])).mono ?_
  rintro w ⟨w0,w4,sw,mw⟩
  refine ⟨by rw [w0,rv,v0],by rw [w4,rv,u4,t4],saved.trans ?_ sw,?_⟩
  · unfold saved;rw [rv];exact st.trans su
  · rw [mw,mv,mu,mt,copyMore _ _ _ _ _ (by omega),sum]

end Memops

/-- The linked memcpy, for arbitrary disjoint slices, including lengths
zero through three and all possible remainders modulo four. -/
theorem memcpy (s : State) (pc : s.rip = 0x205990#64) (d a n sp ret : Nat)
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (h2 : s.regs 2 = BitVec.ofNat 64 n) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (hd : d+n ≤ 2^47) (ha : a+n ≤ 2^47) (hne : d+n ≤ a ∨ a+n ≤ d)
    (hw : s.mem.accessible d n true) (hr : s.mem.accessible a n false)
    (hs : sp+8 ≤ 2^47) (ds : d+n ≤ sp ∨ sp+8 ≤ d)
    (retLo : ret < 2^47) (ra : s.mem.readLE sp 8 = ret) (rs : s.mem.accessible sp 8 false) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 4 = BitVec.ofNat 64 (sp+8) ∧ saved s t ∧
      t.mem = copyMem s.mem d a n := by
  refine chain (Memops.copied s pc d a n h7 h6 h2 hd ha hne hw hr) ?_
  rintro u pu ⟨u0,u4,su,mu⟩
  have usp : (u.regs 4).toNat = sp := by rw [u4,h4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have er : u.mem.readLE (u.regs 4).toNat 8 = ret := by
    rw [usp,mu,← ra]
    apply le_eq;intro x hx1 hx2;exact ite_eq_right (by omega)
  have eu : BitVec.ofNat 64 ret = retAddrOf u := by unfold retAddrOf;rw [er]
  rw [eu]
  refine (copyRet u pu (by rw [er];exact retLo) (by rw [usp,mu];exact rs)).mono ?_
  rintro v ⟨v0,v4,sv,mv⟩
  exact ⟨v0.trans u0,by rw [v4,u4,h4];bv_omega,su.trans sv,mv.trans mu⟩

end HarnessX86.Process
