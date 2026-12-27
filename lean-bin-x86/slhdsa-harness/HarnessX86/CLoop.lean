import HarnessX86.CEmit
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

def sig (z : Args) (p : Spec.Params) (sk pk : Bytes) (ds : List Nat) (i : Nat) :=
  (List.range i).flatMap (item z p sk pk ds)

theorem sigSize (fam : p.family=.shake) : (sig z p sk pk ds i).length=i*p.n :=
  Recovery.flatLen p.n i (fun _ _ => itemLen fam)

theorem sigStep : sig z p sk pk ds (i+1) = sig z p sk pk ds i ++ item z p sk pk ds i := by
  simp [sig,List.range_succ]

theorem sigEq (eq : ds=Spec.wotsDigits p md) (n : r.wlen=p.len) :
    sig z p sk pk ds r.wlen = Spec.wotsSign p md sk pk z.forW.addr := by
  delta sig;delta item;delta value secret
  simp only [Spec.wotsSign,eq,n]

theorem Body.loop (c : Body r) (fam : p.family=.shake) (w : p.n=r.n)
    (budget : origin+4*(r.wlen*r.n) ≤ limit) (fuel : Nat)
    (e : Env r z s.mem origin dp ds pk sk) (pc : s.rip=BitVec.ofNat 64 r.row)
    (u : At r z s origin i (sig z p sk pk ds i)) (left : i+fuel+1=r.wlen) :
    ReachesRet image (BitVec.ofNat 64 r.outer) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (area r z.sp origin) ∧ At r z t origin r.wlen (sig z p sk pk ds r.wlen) := by
  induction fuel generalizing s i with
  | _ =>
    have fit : (i+1)*r.n ≤ r.wlen*r.n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at fit
    have a := c.round fam w e pc u (by omega) (by rw [sigSize fam,w];omega)
    rw [← sigStep] at a
    first
    | rw [show i+1=r.wlen by omega,ite_eq_left rfl] at a
      exact a
    | rename_i n ih
      rw [ite_eq_right (by omega : i+1≠r.wlen)] at a
      refine bind a ?_
      rintro t tp rt ⟨kt,ft,atT⟩
      refine (ih (e.pass c.layout ft rt) tp atT (by omega)).mono ?_
      rintro u ⟨ku,fu,atU⟩
      exact ⟨kt.trans ku,ft.trans fu (fun _ _ o => ⟨o,o⟩),atU⟩

end SignChain
end HarnessX86.Process
