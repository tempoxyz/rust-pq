import HarnessX86.LStep16
import HarnessX86.LStep24
import HarnessX86.LStep32
import HarnessX86.LEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

theorem writeAll (h : Real r) : Write r := by
  rcases h with rfl|rfl|rfl
  · exact write16
  · exact write24
  · exact write32

theorem scaled (l : Layout r) (hh : z.hp≤9) (hi : i<r.l) :
    i*r.n<r.sigLen z ∧ i*r.n+r.n≤r.sigLen z := by
  have lo : 16≤r.n := l.known.shape.min
  have b := (length_bounds l hh).2.2
  have t := Nat.mul_le_mul_right r.n (show i+1≤r.l from hi)
  rw [Nat.succ_mul] at t
  omega

def piece (r : Shape) (z : Args) (m : Memory) (j : Nat) :=
  Digest.cell (Keys.wotsAddr z.address j) r.n (outBytes m (source r z j) r.n)

theorem populate (h : Real r) (k : Nat) (hk : 0<k) (len : i+k=r.l)
    (e : Env r z s.mem pk) (pc : s.rip=BitVec.ofNat 64 r.start) (reg : loading r z s i) :
    ReachesRet image (BitVec.ofNat 64 r.done) s fun t =>
      loading r z t r.l ∧ MemFrame s.mem t.mem [(here r z i,here r z r.l)] ∧
      ∀j,i≤j → j<r.l → outBytes t.mem (here r z j) 64=piece r z s.mem j := by
  have l := layout h
  have cap : r.l≤67 := l.known.shape.cap
  have span := l.fits
  have fr := l.dist
  induction k generalizing i s with
  | zero => omega
  | succ k ih =>
    have hi : i<r.l := by omega
    have ⟨lt,bd⟩ := scaled l e.height.2 hi
    have hs := e.hi
    have ne := e.sigAway
    refine chain (writeAll h s z i hi pc reg e.layer lt (length_bounds l e.height.2).2.1
      (by omega) e.sigTop (by omega) (e.wr (by unfold here;omega) (by unfold here;omega))
      (accessible_mono _ e.sigRd (by unfold source;omega) (by unfold source;omega))) ?_
    rintro t tp ⟨rt,mt⟩
    have f := Keys.filled l.known s.mem (here r z i) (source r z i) z.address i hi 0
    rw [← mt] at f
    obtain ⟨g,b⟩ := f
    change outBytes t.mem (here r z i) 64=piece r z s.mem i at b
    by_cases eq : i+1=r.l
    · rw [ite_eq_left eq] at tp
      rw [eq] at rt
      refine ReachesRet.done tp ⟨rt,g.mono (by simp [here];intros;omega),?_⟩
      intro j ji hj
      rwa [show j=i by omega]
    · rw [ite_eq_right eq] at tp
      have et := e.keep l (g.mono (by simp [here,work];intros;omega))
      refine (ih (by omega) (i:=i+1) (by omega) et tp rt).mono ?_
      rintro u ⟨d,gu,out⟩
      refine ⟨d,g.trans gu (by simp [here];intros;omega),?_⟩
      intro j ji hj
      by_cases a : j=i
      · subst j
        exact (bytes_frame gu _ _ (by simp [here];omega)).trans b
      have := (scaled l e.height.2 hj).2
      rw [out j (by omega) hj,piece,piece,bytes_frame g _ _ (by simp [source,here];omega)]

end Sha.Recover
end HarnessX86.Process
