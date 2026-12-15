import HarnessX86.QStep16
import HarnessX86.QStep24
import HarnessX86.QStep32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

theorem write_all (h : Known q) : Write q := by
  rcases h with rfl|rfl|rfl
  · exact write16
  · exact write24
  · exact write32

abbrev SkRoom (q : Variant) (z : Args) (m : Memory) := Room q z m 4288 728 4336

def atCell (z : Args) (i : Nat) := z.sp+16+64*i

theorem populate (h : Known q) (k : Nat) (hk : 0<k) (l : i+k=q.l)
    (e : SkRoom q z s.mem) (pc : s.rip=BitVec.ofNat 64 q.loop) (r : preparing q z ad s i) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      Kept s t ∧ MemFrame s.mem t.mem [(atCell z i,atCell z q.l)] ∧
      ∀j,i≤j → j<q.l → outBytes t.mem (atCell z j) 64=
        Digest.cell (prfAddr ad j) q.n (outBytes s.mem z.sk q.n) := by
  induction k generalizing i s with
  | zero => omega
  | succ k ih =>
    have hh := h.shape.cap
    have hi : i<q.l := by omega
    have lo := e.lo
    have hs := e.hi
    have ne := e.sk
    refine chain (write_all h s z ad i hi pc r (by omega) e.skHi (by omega)
      (e.wr (by omega) (by omega)) e.skR) ?_
    rintro t tp ⟨rt,c,mt⟩
    have f := filled h s.mem (atCell z i) z.sk ad i hi
    change t.mem=fillBlock q s.mem (atCell z i) z.sk ad i at mt
    rw [← mt] at f
    obtain ⟨g,b⟩ := f
    by_cases eq : i+1=q.l
    · rw [ite_eq_left eq] at tp
      refine ReachesRet.done tp ⟨c,g.mono (by simp [atCell];intros;omega),?_⟩
      intro j ji hj
      rwa [show j=i by omega]
    · rw [ite_eq_right eq] at tp
      have et := e.pass g (by simp [atCell];omega)
      refine (ih (by omega) (i:=i+1) (by omega) et tp rt).mono ?_
      rintro u ⟨d,gu,out⟩
      refine ⟨c.trans d,g.trans gu (by simp [atCell];intros;omega),?_⟩
      intro j ji hj
      by_cases a : j=i
      · subst j
        exact (bytes_frame gu _ _ (by simp [atCell];omega)).trans b
      rw [out j (by omega) hj,bytes_frame g _ _ (by simp [atCell];omega)]

end Sha.Keys
end HarnessX86.Process
