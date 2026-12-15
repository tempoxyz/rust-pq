import HarnessX86.DRound
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

variable {q : Round} {p : Nat}

namespace W32
open Spec.SHA256 (Word round schedule)

theorem Body.run (b : Body q) (pa : sp+q.up=p+q.down) (hs : p+256≤2^47)
    (left : Nat) (hp : 0<left) (eq : i+left=64) (st : Spec.SHA256.State)
    (pc : s.rip=BitVec.ofNat 64 q.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs q.idx=BitVec.ofNat 64 (4*i)) (v : inRegs q s (rounds (schedule bs) st i))
    (hw : s.mem.accessible p 256 false) (c : Rom s.mem) (bank : Bank s.mem p (schedule bs)) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs q.idx=256#64 ∧ stable q.live s t ∧
      t.mem=s.mem ∧ mirrors q t ∧ inRegs q t (rounds (schedule bs) st 64) := by
  induction left generalizing s i with
  | zero => omega
  | succ left ih =>
    have hi : i<64 := by omega
    refine chain (b s sp p i _ _ _ pc h4 ix v hi pa hs hw
      (accessible_mono _ c.read (by omega) (by omega)) (c.k32 hi) (bank i (by rw [sch_size];assumption))) ?_
    rintro t tp ⟨t4,ti,g,m,shadow,regs⟩
    have nv : inRegs q t (rounds (schedule bs) st (i+1)) := by rw [next];exact regs
    by_cases e : left=0
    · have done : i+1=64 := by omega
      rw [ite_eq_left done] at tp
      rw [done] at ti nv
      exact ReachesRet.done tp ⟨t4,ti,g,m,shadow,nv⟩
    rw [ite_eq_right (by omega)] at tp
    refine (ih (i:=i+1) (by omega) (by omega) tp t4 ti nv (m.symm ▸ hw)
      (by rw [m];exact c) (by rw [m];exact bank)).mono ?_
    rintro u ⟨u4,ui,g2,m2,sh,res⟩
    exact ⟨u4,ui,g.trans g2,m2.trans m,sh,res⟩

theorem Body.correct (b : Body q) (pa : sp+q.up=p+q.down) (hs : p+256≤2^47)
    (pc : s.rip=BitVec.ofNat 64 q.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs q.idx=0#64) {st : Spec.SHA256.State} (v : inRegs q s st)
    (hw : s.mem.accessible p 256 false) (c : Rom s.mem) (bank : Bank s.mem p (schedule bs)) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs q.idx=256#64 ∧ stable q.live s t ∧
      t.mem=s.mem ∧ mirrors q t ∧ inRegs q t (rounds (schedule bs) st 64) :=
  b.run (i:=0) pa hs 64 (by decide) rfl st pc h4 ix v hw c bank

end W32


namespace W64
open Spec.SHA512 (Word round schedule)

theorem Body.run (b : Body q) (pa : sp+q.up=p+q.down) (hs : p+640≤2^47)
    (left : Nat) (hp : 0<left) (eq : i+left=80) (st : Spec.SHA512.State)
    (pc : s.rip=BitVec.ofNat 64 q.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs q.idx=BitVec.ofNat 64 (8*i)) (v : inRegs q s (rounds (schedule bs) st i))
    (hw : s.mem.accessible p 640 false) (c : Rom s.mem) (bank : Bank s.mem p (schedule bs)) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs q.idx=640#64 ∧ stable q.live s t ∧
      t.mem=s.mem ∧ mirrors q t ∧ inRegs q t (rounds (schedule bs) st 80) := by
  induction left generalizing s i with
  | zero => omega
  | succ left ih =>
    have hi : i<80 := by omega
    refine chain (b s sp p i _ _ _ pc h4 ix v hi pa hs hw
      (accessible_mono _ c.read (by omega) (by omega)) (c.k64 hi) (bank i (by rw [sch_size];assumption))) ?_
    rintro t tp ⟨t4,ti,g,m,shadow,regs⟩
    have nv : inRegs q t (rounds (schedule bs) st (i+1)) := by rw [next];exact regs
    by_cases e : left=0
    · have done : i+1=80 := by omega
      rw [ite_eq_left done] at tp
      rw [done] at ti nv
      exact ReachesRet.done tp ⟨t4,ti,g,m,shadow,nv⟩
    rw [ite_eq_right (by omega)] at tp
    refine (ih (i:=i+1) (by omega) (by omega) tp t4 ti nv (m.symm ▸ hw)
      (by rw [m];exact c) (by rw [m];exact bank)).mono ?_
    rintro u ⟨u4,ui,g2,m2,sh,res⟩
    exact ⟨u4,ui,g.trans g2,m2.trans m,sh,res⟩

theorem Body.correct (b : Body q) (pa : sp+q.up=p+q.down) (hs : p+640≤2^47)
    (pc : s.rip=BitVec.ofNat 64 q.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs q.idx=0#64) {st : Spec.SHA512.State} (v : inRegs q s st)
    (hw : s.mem.accessible p 640 false) (c : Rom s.mem) (bank : Bank s.mem p (schedule bs)) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs q.idx=640#64 ∧ stable q.live s t ∧
      t.mem=s.mem ∧ mirrors q t ∧ inRegs q t (rounds (schedule bs) st 80) :=
  b.run (i:=0) pa hs 80 (by decide) rfl st pc h4 ix v hw c bank

end W64

end Sha
end HarnessX86.Process
