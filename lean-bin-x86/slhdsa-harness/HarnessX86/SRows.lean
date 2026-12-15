import HarnessX86.SPath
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

def AtRow (v : S) (z : Args) (s : State) (i : Nat) (xs : Bytes) :=
  ∃ ptr cap off, Buffer v z s.mem ptr cap off xs ∧ Row v z s i ptr xs.length

theorem Engine.one (c : Engine v) (fam : p.family=.shake) (w : p.n=v.n) (e : Env v z s.mem)
    (pc : s.rip = BitVec.ofNat 64 v.row) (ar : AtRow v z s i xs) (hi : i<z.k)
    (budget : z.origin+4*(xs.length+(1+z.a)*v.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.k then v.stop else v.row)) s fun t =>
      MemFrame s.mem t.mem (area v z.sp z.origin) ∧ reload v z t ∧
      AtRow v z t (i+1) (xs ++ row z p i) := by
  obtain ⟨ptr,cap,off,bv,r⟩ := ar
  let d := z.ds[i]!
  have g := c.layout
  have b := c.route
  have := e.len
  have hd : d<2^z.a := by
    unfold d
    rw [getElem!_pos z.ds i (by omega : i<z.ds.length)]
    exact e.small _ (List.getElem_mem _)
  rw [Nat.add_mul,Nat.one_mul] at budget
  refine bind (derive g b c.idx c.setup c.node fam w e pc r hi d rfl) ?_
  rintro t tp rt ⟨r1,tag,spill,rd,ft,vt⟩
  have et := e.pass g (smaller ft) rt
  refine bind (emit g b v.secret (.inl rfl) c.secret tp et r1 (bufferPass g e.lo bv ft) (by omega)) ?_
  rintro u up ru ⟨fu,pt,ct,o,vv,r2,kt,_⟩
  change outBytes t.mem (z.sp+v.secret.src) v.n = _ at vt
  rw [vt] at vv
  have eu := et.pass g (wide fu) ru
  have su : Spill v z u.mem i := fun n => (fu.readLE _ _ (b.mark _ _ e.lo n)).trans (spill n)
  refine bind (c.beginPath z u i pt _ up r2 (kt i tag) su e.a.2 e.hi
    (eu.toReady.wr (by omega) (by omega)) eu.book.a) ?_
  rintro a ap _ ⟨ra,ka,ma⟩
  have az := e.a
  have ea : Env v z a.mem := ma ▸ eu
  have part : AtPath v z a i d 0 (xs ++ choose z p i d ++ path z p i d 0) := by
    simp only [path,List.range_zero,List.flatMap_nil,List.append_nil]
    refine ⟨by rw [ma];exact su,?_,ka,pt,ct,o,by rw [ma];exact vv,?_⟩
    · rw [ma,fu.readLE _ _ (b.digit _ _ e.lo),rd]
    · rw [List.length_append,chooseSize fam,w];exact ra
  refine bind (c.runPath fam w hi hd (by rw [List.length_append,chooseSize fam,w];omega)
    (z.a-1) ea ap part (by omega)) ?_
  rintro b1 bp rb ⟨fb,rel,_,_,_,ptr1,ct1,o1,v1,r3⟩
  have eb := ea.pass g fb rb
  refine (c.turn z b1 i _ _ bp r3 rel hi e.k.2 e.hi (eb.toReady.wr (by omega) (by omega))
    eb.book.k).mono ?_
  rintro endS ⟨re,rr,me⟩
  have f : MemFrame s.mem a.mem (area v z.sp z.origin) := by
    rw [ma];exact (smaller ft).trans (wide fu) (fun _ _ o => ⟨o,o⟩)
  rw [row,← List.append_assoc]
  exact ⟨by rw [me];exact f.trans fb (fun _ _ o => ⟨o,o⟩),rr,ptr1,ct1,o1,
    by rw [me];exact v1,re⟩

theorem Engine.rows (c : Engine v) (fam : p.family=.shake) (w : p.n=v.n)
    (budget : z.origin+4*(z.k*((1+z.a)*v.n)) ≤ limit) (fuel : Nat)
    (e : Env v z s.mem) (pc : s.rip = BitVec.ofNat 64 v.row)
    (ar : AtRow v z s i (forest z p i)) (endAt : i+fuel+1=z.k) :
    ReachesRet image (BitVec.ofNat 64 v.stop) s fun t =>
      MemFrame s.mem t.mem (area v z.sp z.origin) ∧ reload v z t ∧ AtRow v z t z.k (forest z p z.k) := by
  induction fuel generalizing s i with
  | _ =>
    have cost : (i+1)*((1+z.a)*v.n) ≤ z.k*((1+z.a)*v.n) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at cost
    have part := c.one fam w e pc ar (by omega) (by rw [forestSize fam,w];omega)
    rw [← SignF.step] at part
    first
    | rw [show i+1=z.k by omega,ite_eq_left rfl] at part
      exact part
    | rename_i n ih
      rw [ite_eq_right (by omega : i+1≠z.k)] at part
      refine bind part ?_
      rintro t tp rt ⟨f,_,a⟩
      refine (ih (e.pass c.layout f rt) tp a (by omega)).mono ?_
      rintro u ⟨g,k0,r0⟩
      exact ⟨f.trans g (fun _ _ o => ⟨o,o⟩),k0,r0⟩

end SignF
end HarnessX86.Process
