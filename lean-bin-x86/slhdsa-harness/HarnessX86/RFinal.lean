import HarnessX86.RTake16
import HarnessX86.RLengths
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

def CloneFinal (r : R) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.last → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp+r.frame ≤ 2^47 → s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.aa) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+r.acc) ∧ t.regs 2 = 208 ∧ saved s t ∧
      t.mem = s.mem.writeLE (sp-8) 8 r.lastCopy

macro "r_last" : tactic => `(tactic| (
  rintro s sp pc h4 lo hi hw ⟨ha,hg⟩
  janus64_run until [0x205990]
  all_goals repeat' first | apply And.intro | rfl | bv_omega))

theorem last16 : CloneFinal v16 := by r_last
theorem last24 : CloneFinal v24 := by r_last
theorem last32 : CloneFinal v32 := by r_last

def FinalOut (r : R) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.lastPerm → s.regs 4 = BitVec.ofNat 64 sp →
    sp+r.acc ≤ 2^47 → s.mem.accessible sp r.acc true →
    ReachesRet image (BitVec.ofNat 64 r.path) s fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs r.seedR = s.regs r.seedR ∧
      (r.n ≠ 24 → u.regs 14 = s.regs 14) ∧
      u.mem = copyMem s.mem (sp+r.tmp) (sp+r.aa) r.n

theorem out16 : FinalOut v16 := by
  intro s sp pc h4 hi hw
  exact (take16 s sp pc h4 hi hw).mono fun _ h =>
    ⟨h.2.1.trans h4,h.1.r15,fun _ => h.1.r14,h.2.2⟩

theorem pullFinal {idx hd : Nat} (l : Layout r) (idx4 : 4 ≠ idx)
    (seed : r.seedR ∈ Stream.live) (ns : r.seedR ≠ idx) (ns' : r.n ≠ 24 → 14 ≠ idx)
    (setup : ∀ s : State, s.rip = BitVec.ofNat 64 r.lastPerm →
      ReachesRet image (BitVec.ofNat 64 hd) s fun t =>
        t.regs 0 = 0 ∧ t.regs idx = 0 ∧ Stream.Keep idx s t ∧ t.mem = s.mem)
    (pull : Stream.Pull hd r.path idx r.tmp r.aa r.n r.acc) : FinalOut r := by
  intro s sp pc h4 hi hw
  refine chain (setup s pc) ?_
  rintro t tp ⟨t0,ti,kt,mt⟩
  refine (pull.loop idx4 (.inl l.tmp) sp hi r.n t 0 (Nat.zero_add _)
    (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt l.positive))];exact tp)
    ((kt 4 (by decide) idx4).trans h4) t0 ti (by rw [mt];exact hw)).mono ?_
  rintro u ⟨ku,mu⟩
  have k := kt.trans ku
  exact ⟨(k 4 (by decide) idx4).trans h4,k r.seedR seed ns,fun nn => k 14 (by decide) (ns' nn),
    by rw [mu,mt];rfl⟩

theorem out24 : FinalOut v24 := by
  refine pullFinal (idx:=14) layout24 (by decide) (by decide) (by decide) (by decide) ?_ squeeze24
  intro s pc
  janus64_run until [0x21f8d5]
  intro i hi ne;simp [Stream.live] at hi
  simp [setRegF,ne,show i≠0 by omega]

theorem out32 : FinalOut v32 := by
  refine pullFinal (idx:=12) layout32 (by decide) (by decide) (by decide) (by decide) ?_ squeeze32
  intro s pc
  janus64_run until [0x223185]
  intro i hi ne;simp [Stream.live] at hi
  simp [setRegF,ne,show i≠0 by omega]

structure Final (r : R) : Prop where
  dup : CloneFinal r
  zero : Clean r r.lastCopy r.lastPad
  pad : FinalPad r
  out : FinalOut r
  index : r.seedR = 12 ∨ r.seedR = 15

theorem final16 : Final v16 := ⟨last16,tail16,finalPad16,out16,by decide⟩

theorem final24 : Final v24 := ⟨last24,tail24,finalPad24,out24,by decide⟩

theorem final32 : Final v32 := ⟨last32,tail32,finalPad32,out32,by decide⟩

end Recovery
end HarnessX86.Process
