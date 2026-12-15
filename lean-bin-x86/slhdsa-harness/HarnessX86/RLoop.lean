import HarnessX86.RStep
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def Safe (r : R) := ∀ sp, Outside (sp+r.be) 12 (stepWrites r sp) ∧
  Outside (sp+r.treeBE) 8 (stepWrites r sp)

theorem safe16 : Safe v16 := by
  intro sp;simp [stepWrites,ab] <;> omega

theorem safe24 : Safe v24 := by
  intro sp;simp [stepWrites,ab] <;> omega

theorem safe32 : Safe v32 := by
  intro sp;simp [stepWrites,ab] <;> omega

theorem seedFar (l : Layout r) (e : Space r z m) : Outside z.seed r.n (stepWrites r z.sp) := by
  have lo := e.lo
  have sep := e.seedApart
  have a := l.between
  have b := l.above
  have x := l.xb
  have t := l.tmp
  have f : r.frame = r.acc+264 := rfl
  simp [stepWrites,ab];omega

theorem Step.loop (h : Step r) (safe : Safe r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 (if j=15 then r.done else r.body))
    (rj : s.regs r.jr = BitVec.ofNat 64 j) (hi : i < 256)
    (words : j < 15 → Fields r z s.mem i)
    (p : Spec.Params) (fam : p.family = .shake) (hn : p.n = r.n) (k : Nat) (hk : j+k ≤ 15) :
    ReachesRet image (BitVec.ofNat 64 (if j+k=15 then r.done else r.body)) s fun t =>
      Core r z t i ∧ t.regs r.jr = BitVec.ofNat 64 (j+k) ∧ MemFrame s.mem t.mem (stepWrites r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n =
        Spec.chain p (outBytes s.mem (z.sp+r.x) r.n) j k
          (outBytes s.mem z.seed r.n) {z.address with word2 := i} := by
  induction k with
  | zero => exact ReachesRet.done pc ⟨c,rj,MemFrame.refl _ _,rfl⟩
  | succ k ih =>
    refine bind (ih (by omega)) ?_
    rintro t tp rt ⟨ct,tj,ft,et⟩
    rw [ite_eq_right (by omega : j+k ≠ 15)] at tp
    have fields := (words (by omega)).pass ft (safe _).1 (safe _).2
    refine (h.run (e.step ft rt) ct tp tj hi (by omega) fields).mono ?_
    rintro u ⟨cu,uj,fu,eu⟩
    refine ⟨cu,uj,ft.trans fu (fun _ _ f => ⟨f,f⟩),?_⟩
    rw [eu,chainInput,chainHead,et,bytes_frame ft _ _ (seedFar h.layout e)]
    simp only [Spec.chain,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Spec.F,fam,hn]
    rfl

end Recovery
end HarnessX86.Process
