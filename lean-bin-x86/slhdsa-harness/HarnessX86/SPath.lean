import HarnessX86.SNode
import HarnessX86.SPrf
import HarnessX86.SControl
import HarnessX86.SAppend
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

structure Engine (v : S) : Prop where
  layout : Layout v
  route : Routing v
  node : Node.Code v.node
  idx : Index v
  setup : Setup v
  beginPath : Begin v
  pos : Position v
  launch : Launch v
  next : More v
  turn : Turn v
  secret : Append.Code v.secret
  auth : Append.Code v.sibling

theorem engine16 : Engine s16 :=
  ⟨layout16,route16,Node.code16,index16,setup16,begin16,pos16,launch16,more16,
    turn16,Append.codeSecret16,Append.codeSibling16⟩
theorem engine24 : Engine s24 :=
  ⟨layout24,route24,Node.code24,index24,setup24,begin24,pos24,launch24,more24,
    turn24,Append.codeSecret24,Append.codeSibling24⟩
theorem engine32 : Engine s32 :=
  ⟨layout32,route32,Node.code32,index32,setup32,begin32,pos32,launch32,more32,
    turn32,Append.codeSecret32,Append.codeSibling32⟩

def AtPath (v : S) (z : Args) (s : State) (i d j : Nat) (xs : Bytes) :=
  Spill v z s.mem i ∧ s.mem.readLE (z.sp+v.digit) 4 = d ∧ Counters v z s i j ∧
  ∃ ptr cap off, Buffer v z s.mem ptr cap off xs ∧ Row v z s i ptr xs.length

theorem Engine.step (c : Engine v) (fam : p.family=.shake) (w : p.n=v.n) (e : Env v z s.mem)
    (pc : s.rip = BitVec.ofNat 64 v.path) (r : AtPath v z s i d j xs)
    (hi : i<z.k) (hj : j<z.a) (hd : d<2^z.a) (budget : z.origin+4*(xs.length+v.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=z.a then v.back else v.path)) s fun t =>
      MemFrame s.mem t.mem (area v z.sp z.origin) ∧ reload v z t ∧
      AtPath v z t i d (j+1) (xs ++ sibling z p i d j) := by
  obtain ⟨sp,rd,k,ptr,cap,off,vec,r⟩ := r
  have g := c.layout
  have b := c.route
  refine bind (child g b c.pos c.launch c.node fam w e pc r k hi hj hd rd) ?_
  rintro t tp rt ⟨ar,ak,ft,vt⟩
  have small := workLocal ft
  have et := e.pass g (smaller small) rt
  refine bind (emit g b v.sibling (.inr rfl) c.auth tp et ar (bufferPass g e.lo vec small) budget) ?_
  rintro u up ru ⟨fu,pt,ct,o,bv,r0,_,more⟩
  obtain ⟨next,rel⟩ := more rfl
  have eu := et.pass g (wide fu) ru
  rw [g.two.2.2.2.1,vt] at bv
  have full : MemFrame s.mem u.mem (steps v z.sp z.origin) :=
    ft.trans fu (by simp [steps,work,callArea];intros;omega)
  have bp : Spill v z u.mem i := fun a =>
    (full.readLE _ _ (b.mark _ _ e.lo a)).trans (sp a)
  refine (c.next z u i j _ _ up r0 (next i j ak) bp rel hj e.a.2 e.hi
    (eu.toReady.wr (by omega) (by omega))).mono ?_
  rintro a ⟨ra,ka,rr,am⟩
  refine ⟨by rw [am];exact wide full,rr,by rw [am];exact bp,?_,ka,pt,ct,o,by rw [am];exact bv,?_⟩
  · rw [am,full.readLE _ _ (b.digit _ _ e.lo),rd]
  · rw [List.length_append,sibSize fam,w];exact ra

theorem Engine.runPath (c : Engine v) (fam : p.family=.shake) (w : p.n=v.n)
    (hi : i<z.k) (hd : d<2^z.a) (budget : z.origin+4*(xs.length+z.a*v.n) ≤ limit) (fuel : Nat)
    (e : Env v z s.mem) (pc : s.rip = BitVec.ofNat 64 v.path)
    (r : AtPath v z s i d j (xs ++ path z p i d j)) (endAt : j+fuel+1=z.a) :
    ReachesRet image (BitVec.ofNat 64 v.back) s fun t =>
      MemFrame s.mem t.mem (area v z.sp z.origin) ∧ reload v z t ∧
      AtPath v z t i d z.a (xs ++ path z p i d z.a) := by
  induction fuel generalizing s j with
  | _ =>
    have cost : (j+1)*v.n ≤ z.a*v.n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at cost
    have step := c.step fam w e pc r hi (by omega) hd
      (by rw [List.length_append,pathSize fam,w];omega)
    rw [List.append_assoc,← pathStep] at step
    first
    | rw [show j+1=z.a by omega,ite_eq_left rfl] at step
      exact step
    | rename_i n ih
      rw [ite_eq_right (by omega : j+1≠z.a)] at step
      refine bind step ?_
      rintro t tp rt ⟨f,_,a⟩
      refine (ih (e.pass c.layout f rt) tp a (by omega)).mono ?_
      rintro u ⟨g,k0,r0⟩
      exact ⟨f.trans g (fun _ _ o => ⟨o,o⟩),k0,r0⟩

end SignF
end HarnessX86.Process
