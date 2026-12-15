import HarnessX86.FBranch
import HarnessX86.FSibling
import HarnessX86.FUp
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

structure Places (f : F) : Prop where
  walk : ∀ sp, Outside (sp+40) 8 (climbAreas f sp) ∧
    Outside (sp+f.a) 8 (climbAreas f sp) ∧ Outside (sp+f.sig) 8 (climbAreas f sp) ∧
    Outside (sp+f.len) 8 (climbAreas f sp) ∧ Outside (sp+f.be) 8 (climbAreas f sp)
  root : ∀ sp, Outside (sp+f.acc) 208 (nodeAreas f sp) ∧ Outside (sp+f.idx) 8 (climbAreas f sp)
  table : ∀ sp, Outside (sp+f.d) 8 (rowAreas f sp) ∧ Outside (sp+f.a) 8 (rowAreas f sp) ∧
    Outside (sp+f.sig) 8 (rowAreas f sp) ∧ Outside (sp+f.len) 8 (rowAreas f sp) ∧
    Outside (sp+f.num) 8 (rowAreas f sp) ∧ Outside (sp+f.dp) 8 (rowAreas f sp) ∧
    Outside (sp+f.tree) 8 (rowAreas f sp) ∧ Outside (sp+f.be) 8 (rowAreas f sp) ∧
    Outside (sp+f.stride) 8 (rowAreas f sp) ∧ Outside (sp+16) 24 (rowAreas f sp) ∧
    Outside (sp+52) 8 (rowAreas f sp)
  bounds : f.idx+8 ≤ f.acc

macro "f_places" : tactic => `(tactic| (
  refine ⟨?_,?_,?_,by decide⟩ <;> intro sp <;>
    simp [rowAreas,nodeAreas,climbAreas,hashAreas,block] <;> omega))

theorem places16 : Places f16 := by f_places
theorem places24 : Places f24 := by f_places
theorem places32 : Places f32 := by f_places

theorem wideRows (g : Layout f) (o : Places f) (b : MemFrame m m1 (rowAreas f sp)) :
    MemFrame m m1 (work f sp) := by
  have := g.between
  have := g.above
  have := g.along
  have := g.tmp
  have := g.apart
  have := o.bounds
  exact b.mono (by simp [work,rowAreas,nodeAreas,climbAreas,hashAreas,block];intros;omega)

theorem Space.small (e : Space f z m) : z.k*(z.a+1) ≤ 525 :=
  Nat.mul_le_mul e.k.2 (Nat.add_le_add_right e.a.2 1)

structure Walk (f : F) (z : Args) (m : Memory) (a : Nat) : Prop where
  space : Space f z m
  fixed : Fixed f z m
  start : m.readLE (z.sp+40) 8 = a
  size : m.readLE (z.sp+f.a) 8 = z.a
  sig : m.readLE (z.sp+f.sig) 8 = z.sig
  len : m.readLE (z.sp+f.len) 8 = z.len
  cut : a+z.a ≤ z.k*(z.a+1)

theorem fixedPass (d : Fixed f z m) (g : MemFrame m m1 rs) (h : Outside (z.sp+28) 12 rs)
    (t : Outside (z.sp+f.be) 8 rs) : Fixed f z m1 := by
  exact ⟨(g.readLE _ _ (h.of_sub (by omega) (by omega))).trans d.layer,(g.readLE _ _ t).trans d.tree,
    (g.readLE _ _ (h.of_sub (by omega) (by omega))).trans d.typ,
    (g.readLE _ _ (h.of_sub (by omega) (by omega))).trans d.kp⟩

theorem Walk.pass (d : Walk f z m a) (g : Layout f) (o : Places f)
    (v : MemFrame m m1 (climbAreas f z.sp)) (r : m1.regions = m.regions) : Walk f z m1 a := by
  have := g.low
  have := g.between
  have := g.along
  have := g.apart
  have := g.tmp
  obtain ⟨i,b,s,l,t⟩ := o.walk z.sp
  exact ⟨d.space.worked (wideClimb g v) r,fixedPass d.fixed v
    (by simp [climbAreas,hashAreas,block];omega) t,(v.readLE _ _ i).trans d.start,
    (v.readLE _ _ b).trans d.size,(v.readLE _ _ s).trans d.sig,(v.readLE _ _ l).trans d.len,d.cut⟩

structure Path (f : F) : Prop where
  layout : Layout f
  places : Places f
  load : GetSibling f
  branch : ∃ left right, Branch f left right
  move : ∃ pc, Transfer f pc ∧ Continue f pc

theorem path16 : Path f16 := ⟨layout16,places16,get16,⟨_,_,branch16⟩,⟨_,transfer16,more16⟩⟩
theorem path24 : Path f24 := ⟨layout24,places24,get24,⟨_,_,branch24⟩,⟨_,transfer24,more24⟩⟩
theorem path32 : Path f32 := ⟨layout32,places32,get32,⟨_,_,branch32⟩,⟨_,transfer32,more32⟩⟩

end Forest
end HarnessX86.Process
