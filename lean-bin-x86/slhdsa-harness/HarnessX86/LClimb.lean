import HarnessX86.LChoose24
import HarnessX86.LChoose32
import HarnessX86.LSmall
import HarnessX86.LWide
import HarnessX86.LLatch16
import HarnessX86.LLatch24
import HarnessX86.LLatch32
import HarnessX86.LStart
import HarnessX86.LEndpoint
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
variable {j0 idx h : Nat}

def wide24 : Wide l24 :=
  ⟨Or.inr (Or.inl rfl),by decide,by decide,prepared24,choose24,prepared24_ok⟩
def wide32 : Wide l32 :=
  ⟨Or.inr (Or.inr rfl),by decide,by decide,prepared32,choose32,prepared32_ok⟩

theorem code (h : Real r) : Step r ∧ Latch r := by
  rcases h with rfl|rfl|rfl
  · exact ⟨step16,latch16⟩
  · exact ⟨wide24.step,latch24⟩
  · exact ⟨wide32.step,latch32⟩

theorem one (h : Real r) (hp : Params p r) (e : Env r z s.mem pk)
    (pc : s.rip=BitVec.ofNat 64 r.body) (gs : pathRegs r z s i idx) (bk : pathBook r z s.mem)
    (hi : i<z.hp) (jb : idx<2^32) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then r.finish else r.body)) s fun t =>
      pathRegs r z t (i+1) (idx/2) ∧ pathBook r z t.mem ∧ MemFrame s.mem t.mem (trail r z) ∧
      node r z.sp t=combined r z s.mem p pk (node r z.sp s) i idx := by
  have l := layout h
  have hi0 := e.hi
  have fr := l.dist
  have sz := l.fits
  obtain ⟨enter,latch⟩ := code h
  refine chain (enter p pk s z i idx hp e pc gs bk hi jb) ?_
  rintro t tp ⟨t4,reg,ft,out⟩
  refine (latch t z i idx _ tp t4 reg (pathBook.pass h bk ft) hi e.height.2 jb (by omega) e.align
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) out).mono ?_
  rintro u ⟨ru,nu,fu⟩
  have f := ft.trans fu (rs'' := trail r z) (fun _ _ o => ⟨o,o⟩)
  exact ⟨ru,pathBook.pass h bk f,f,nu⟩

theorem climb (h : Real r) (hp : Params p r) (e : Env r z s.mem pk)
    (pc : s.rip=BitVec.ofNat 64 r.body) (gs : pathRegs r z s 0 z.kp)
    (bk : pathBook r z s.mem) (k : Nat) (hk : k≤z.hp) :
    ReachesRet image (BitVec.ofNat 64 (if k=z.hp then r.finish else r.body)) s fun t =>
      pathRegs r z t k (z.kp/2^k) ∧ pathBook r z t.mem ∧ MemFrame s.mem t.mem (trail r z) ∧
      node r z.sp t=Spec.climb p (node r z.sp s) z.kp z.kp (auth r z s.mem) k pk (Recovery.treeAdr z) := by
  have l := layout h
  induction k with
  | zero =>
    rw [ite_eq_right (Nat.ne_of_lt e.height.1)]
    exact ReachesRet.done pc ⟨by simpa using gs,bk,MemFrame.refl _ _,rfl⟩
  | succ k ih =>
    refine chain (ih (by omega)) ?_
    rintro t tp ⟨rt,bt,ft,vt⟩
    rw [ite_eq_right (by omega : k≠z.hp)] at tp
    have g := trailFits h ft
    have et := e.keep l g
    have jb := Nat.lt_of_le_of_lt (Nat.div_le_self z.kp (2^k)) e.kp
    have atx : auth r z t.mem=auth r z s.mem := by
      have o := e.sigOut l
      rw [Shape.sigLen,Nat.add_mul] at o
      exact bytes_frame g _ _ (o.of_sub (by omega) (by omega))
    refine (one h hp et tp rt bt hk jb).mono ?_
    rintro w ⟨rw',bw,fw,out⟩
    rw [Auth.descend z.kp,Auth.step _ _ _ _ _ _ _ _ (fun _ _ => rfl) rfl]
    unfold combined at out
    rw [← auth_eq hp hk,atx,vt] at out
    exact ⟨rw',bw,ft.trans fw (fun _ _ o => ⟨o,o⟩),out⟩

end Sha.Recover
end HarnessX86.Process
