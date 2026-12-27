import HarnessX86.RMove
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

theorem authPass (e : PathEnv r z m) (l : Layout r) (f : MemFrame m m1 (trail r z.sp)) :
    auth r z m1 = auth r z m ∧ seedBytes r z m1 = seedBytes r z m := by
  have ff := trailFits l f
  have ss := e.sep
  have sk := e.space.seedApart
  rw [R.sigLen,Nat.add_mul] at ss
  exact ⟨bytes_frame ff _ _ (by simp [stackPart];simp [R.frame] at ss;omega),
    bytes_frame ff _ _ (by simp [stackPart];simp [R.frame] at sk;omega)⟩

theorem Path.iterate (c : Path r) (e : PathEnv r z s.mem)
    (pc : s.rip = BitVec.ofNat 64 r.climb) (v : walk r z s 0 z.kp)
    (p : Spec.Params) (prof : Profile r p) (pos : 0 < z.hp) (k : Nat) (hk : k ≤ z.hp) :
    ReachesRet image (BitVec.ofNat 64 (if k=z.hp then r.finish else r.climb)) s fun t =>
      walk r z t k (z.kp/2^k) ∧ MemFrame s.mem t.mem (trail r z.sp) ∧
      outBytes t.mem (z.sp+r.tmp) r.n =
        Spec.climb p (outBytes s.mem (z.sp+r.tmp) r.n) z.kp z.kp (auth r z s.mem) k
          (seedBytes r z s.mem) (treeAdr z) := by
  induction k with
  | zero =>
    rw [ite_eq_right (by omega : 0 ≠ z.hp)]
    exact ReachesRet.done pc ⟨by simpa using v,MemFrame.refl _ _,rfl⟩
  | succ k ih =>
    refine bind (ih (by omega)) ?_
    rintro t tp rt ⟨walkT,ft,vt⟩
    rw [ite_eq_right (by omega : k ≠ z.hp)] at tp
    have et := e.pass c.lay c.geo ft rt
    have jb := Nat.lt_of_le_of_lt (Nat.div_le_self z.kp (2^k)) e.space.kp
    obtain ⟨atx,st⟩ := authPass e c.lay ft
    refine (c.one et tp walkT hk jb p prof).mono ?_
    rintro w ⟨vw,fw,out⟩
    rw [Auth.descend z.kp,Auth.step _ _ _ _ _ _ _ _ (fun _ _ => rfl) rfl]
    rw [atx,st,vt] at out
    exact ⟨vw,ft.trans fw (fun _ _ o => ⟨o,o⟩),out⟩

end Recovery
end HarnessX86.Process
