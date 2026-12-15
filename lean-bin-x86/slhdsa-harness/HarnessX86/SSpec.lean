import HarnessX86.SConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def sib (d j : Nat) := (d / 2^j) ^^^ 1
def pos (a i d j : Nat) := Forest.index i (a-j) (sib d j)

theorem sibBound (hd : d < 2^a) (hj : j<a) : sib d j < 2^(a-j) := by
  apply Nat.xor_lt_two_pow
  · rwa [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  · exact Nat.one_lt_two_pow (by omega)

theorem fits (hd : d < 2^a) (hj : j<a) (ha : a≤14) (hi : i<35) : X.fits (pos a i d j) j := by
  have last := sibBound hd hj
  have small : (i+1)*2^a ≤ 2^32 := Nat.le_trans (Nat.mul_le_mul hi
    (Nat.pow_le_pow_right (by decide : 0<2) ha)) (by decide)
  have lim : pos a i d j + 1 ≤ (i+1)*2^(a-j) := by
    rw [Nat.succ_mul];unfold pos Forest.index;omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ lim) ?_
  rwa [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (by omega)]

def choose (z : Args) (p : Spec.Params) (i d : Nat) :=
  Spec.forsSkGen p z.sk z.pk z.address (Forest.index i z.a d)
def sibling (z : Args) (p : Spec.Params) (i d j : Nat) :=
  Spec.forsNode p z.sk (pos z.a i d j) j z.pk z.address
def path (z : Args) (p : Spec.Params) (i d j : Nat) :=
  (List.range j).flatMap (sibling z p i d)
def row (z : Args) (p : Spec.Params) (i : Nat) :=
  choose z p i z.ds[i]! ++ path z p i z.ds[i]! z.a
def forest (z : Args) (p : Spec.Params) (k : Nat) :=
  (List.range k).flatMap (row z p)

theorem forest_eq (h : z.ds = Spec.base2b md p.a p.k) (a : z.a=p.a) (k : z.k=p.k) :
    forest z p z.k = Spec.forsSign p md z.sk z.pk z.address := by
  delta forest; delta row; delta choose path; delta sibling; delta pos; delta sib Forest.index
  simp only [h,a,k,Spec.forsSign]

theorem chooseSize (fam : p.family = .shake) : (choose z p i d).length = p.n := by
  simp only [choose,Spec.forsSkGen,Spec.PRF,fam,Spec.shake256_length]

theorem sibSize (fam : p.family = .shake) : (sibling z p i d j).length = p.n := by
  unfold sibling
  cases j <;> simp only [Spec.forsNode,Spec.F,Spec.H,fam,Spec.shake256_length]

theorem pathStep : path z p i d (j+1) = path z p i d j ++ sibling z p i d j := by
  simp [path,List.range_succ]

theorem pathSize (fam : p.family = .shake) : (path z p i d j).length = j*p.n := by
  induction j with
  | zero => simp [path]
  | succ j ih => rw [pathStep,List.length_append,ih,sibSize fam,Nat.succ_mul]

theorem step : forest z p (i+1) = forest z p i ++ row z p i := by
  simp [forest,List.range_succ]

theorem forestSize (fam : p.family = .shake) : (forest z p i).length = i*((1+z.a)*p.n) := by
  induction i with
  | zero => simp [forest]
  | succ i ih =>
    rw [step,List.length_append,ih,row,List.length_append,chooseSize fam,pathSize fam,Nat.succ_mul,
      Nat.add_mul,Nat.one_mul]

end SignF
end HarnessX86.Process
