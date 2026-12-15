import HarnessX86.FStep
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

theorem localParity (a j idx i : Nat) (h : j < a) :
    (idx/2^j)%2 = ((i*2^a+idx)/2^j)%2 := by
  have e : i*2^a = (i*2^(a-(j+1)))*2*2^j := by
    rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.pow_succ',← Nat.pow_add,Nat.sub_add_cancel h]
  rw [e,Nat.add_comm _ idx,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  omega

theorem Walk.trail (d : Walk f z m a) (g : Layout f) (v : MemFrame m m1 (climbAreas f z.sp)) :
    Forest.trail f z m1 a = Forest.trail f z m a ∧ outBytes m1 z.seed f.n = outBytes m z.seed f.n := by
  have e := d.space
  have := e.sigAway
  have := e.seedAway
  have full := e.enough
  have sub := Nat.mul_le_mul_right f.n d.cut
  rw [Nat.add_mul] at sub
  unfold F.total at full
  have fr : f.frame=f.acc+264 := rfl
  have fw := wideClimb g v
  exact ⟨bytes_frame fw _ _ (by simp [work];omega),bytes_frame fw _ _ (by simp [work];omega)⟩

/-- The FORS tree index includes the tree number. Its low a bits still
select the same left/right order as the digest digit. -/
theorem Path.climb (b : Path f) (d : Walk f z s.mem a) (c : Core f z s)
    (pc : s.rip = BitVec.ofNat 64 f.climb) (vh : s.regs f.hreg = 0)
    (jj : s.regs 15 = BitVec.ofNat 64 x) (jb : x < 2^32)
    (prof : Profile f p z) (digit : Nat) (same : ∀ u, u < z.a → (digit/2^u)%2 = (x/2^u)%2)
    (k : Nat) (hk : k ≤ z.a) :
    ReachesRet image (BitVec.ofNat 64 (if k=z.a then f.preFold else f.climb)) s fun t =>
      Core f z t ∧ t.regs 15 = BitVec.ofNat 64 (x/2^k) ∧ t.regs f.hreg = BitVec.ofNat 64 k ∧
      MemFrame s.mem t.mem (climbAreas f z.sp) ∧
      outBytes t.mem (z.sp+f.x) f.n = Spec.climb p (outBytes s.mem (z.sp+f.x) f.n)
        digit x (trail f z s.mem a) k (outBytes s.mem z.seed f.n) z.address := by
  induction k with
  | zero =>
    have := d.space.a
    rw [ite_eq_right (by omega : 0 ≠ z.a)]
    exact ReachesRet.done pc ⟨c,by simpa using jj,vh,MemFrame.refl _ _,rfl⟩
  | succ k ih =>
    refine bind (ih (by omega)) ?_
    rintro t tp rt ⟨ct,t15,th,ft,vt⟩
    rw [ite_eq_right (by omega : k ≠ z.a)] at tp
    have dt := d.pass b.layout b.places ft rt
    have jt := Nat.lt_of_le_of_lt (Nat.div_le_self x (2^k)) jb
    obtain ⟨at',sk⟩ := d.trail b.layout ft
    refine (b.step dt ct tp th t15 hk jt prof).mono ?_
    rintro u ⟨cu,u15,uh,fu,vu⟩
    rw [Auth.descend x,Auth.step _ _ _ _ _ _ _ _ (fun t lt => same t (by omega)) (same k hk)]
    rw [at',sk,vt] at vu
    exact ⟨cu,u15,uh,ft.trans fu (fun _ _ o => ⟨o,o⟩),vu⟩

end Forest
end HarnessX86.Process
