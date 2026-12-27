import HarnessX86.VSlots
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

structure Digest (p : Spec.Params) (ptr off : Nat) : Prop where
  base : Arena.base ≤ ptr
  top : ptr+p.m ≤ Arena.base+off
  cap : off ≤ limit

theorem Digest.small (d : Digest p ptr off) : ptr+p.m ≤ cursor := by
  have : Arena.base+limit = cursor := rfl
  have := d.top
  have := d.cap
  omega

theorem Profile.cut (pr : Profile v p) : p.k*p.a ≤ 8*p.mdBytes ∧ p.mdBytes ≤ p.m ∧ p.mdBytes ≤ 64 := by
  have := pr.valid.m_eq
  have := pr.digest
  unfold Spec.Params.mdBytes at *
  omega

theorem leftFits (pr : Profile v p) (g : Layout v) :
    inputBase ≤ v.fs ∧ v.fs+p.forsSigBytes ≤ bssEnd := by
  obtain ⟨a,b,_,_,_⟩ := pr.fits g
  simp only [V.ht,V.fs,V.signature,seed] at *;omega

theorem forestInputs (g : Layout v) (r : Places v) (pr : Profile v p) (e : Area v sp m)
    (pool : Pool m off) (budget : off+3072 ≤ limit) (d : Digest p ptr off)
    (ht : T < 2^64) (hl : L < 2^32) (point : Forest.Point (v.fargs p sp ptr T L) m) :
    Forest.Inputs v.f (v.fargs p sp ptr T L) m off := by
  have lo := e.lo
  have top := e.hi
  have al := e.al
  have sz := g.room.2
  have align := g.aligned.2
  have width := g.n
  have bounds := g.buf
  have fr : v.frame=v.save+56 := rfl
  have ad := r.ad
  have aa := pr.valid.a_pos
  have ab := pr.valid.a_le
  have ka := pr.valid.k_pos
  have kb := pr.valid.k_le
  obtain ⟨_,_,_,bl,bh⟩ := pr.fits g
  obtain ⟨a,b⟩ := leftFits pr g
  obtain ⟨_,_,x,y,z⟩ := bot
  obtain ⟨bits,bs,sm⟩ := pr.cut
  have botA := d.base
  have prior := d.top
  have mx := d.small
  have total : v.f.total (v.fargs p sp ptr T L) ≤ p.forsSigBytes := by
    change p.k*(p.a+1)*v.f.n ≤ p.k*(1+p.a)*p.n
    rw [g.n,pr.width,Nat.add_comm p.a 1]
    exact Nat.le_refl _
  have fs : Forest.Space v.f (v.fargs p sp ptr T L) m := by
    refine ⟨?_,?_,?_,e.wr ?_ ?_,e.const,?_,?_,e.rd ?_ ?_,?_,?_,e.rd ?_ ?_,total,⟨aa,ab⟩,⟨ka,kb⟩,
      ?_,ht,hl⟩ <;> (try dsimp only [V.fargs]) <;> omega
  refine ⟨fs,pool,budget,?_,?_,e.wr ?_ ?_,?_,?_,accessible_read_of_write _ (e.wr ?_ ?_),point,
      ?_,?_,?_,bits,sm,?_,pool.rd ?_ ?_,?_⟩ <;> (try dsimp only [V.fargs]) <;> omega

theorem fromFo (l : Layout v) (lo : bssEnd+2048 ≤ sp)
    (f : MemFrame m m1 (Forest.changed v.f (sp-32-v.f.frame) (sp+v.node) off)) :
    MemFrame m m1 (paths v sp) := by
  have := l.room.2
  exact f.mono (by simp [Forest.changed,Forest.stack,paths,l.n];intros;omega)

structure Branch (v : V) : Prop where
  tail : Tail v
  prepare : Form v
  spots : Places v
  fors : Forest.Code v.f

theorem branch16 : Branch v16 := ⟨tail16,form16,places16,Forest.code16⟩
theorem branch24 : Branch v24 := ⟨tail24,form24,places24,Forest.code24⟩
theorem branch32 : Branch v32 := ⟨tail32,form32,places32,Forest.code32⟩

end Verify
end HarnessX86.Process
