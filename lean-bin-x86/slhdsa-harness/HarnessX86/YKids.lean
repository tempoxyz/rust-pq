import HarnessX86.YRec
import HarnessX86.YChildren
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

theorem branches (g : known c) : Left c ∧ Right c := by
  rcases g with rfl|rfl|rfl
  · exact ⟨left16,right16⟩
  · exact ⟨left24,right24⟩
  · exact ⟨left32,right32⟩

def Info (c : Code) (z : Args) (m : Memory) (h : Nat) :=
  m.readLE (z.sp+c.dest) 8=z.d ∧ (c.size=16 → m.readLE (z.sp+40) 8=h+1)

theorem Info.pass (l : Layout c) (s : Info c z m h) (f : MemFrame m m1 rs)
    (o : Outside (z.sp+8) (c.children-8) rs)
    (early : c.size=16 → 48≤c.children) : Info c z m1 h := by
  have st := l.dest
  have en := l.between
  refine ⟨(f.readLE _ _ (o.of_sub (by omega) (by omega))).trans s.1,?_⟩
  intro t
  have := early t
  exact (f.readLE _ _ (o.of_sub (by omega) (by omega))).trans (s.2 t)

theorem early (g : known c) : c.size=16 → 48≤c.children := by
  rcases g with rfl|rfl|rfl <;> decide

theorem leftFacts (g : known c) (e : Env c z (h+1) s.mem) (lh : h+1<2^32)
    (mt : t.mem=(leftMem c s.mem z h).writeLE (z.sp-8) 8 c.left) :
    MemFrame s.mem t.mem [(z.sp-8,z.sp+c.children)] ∧ Info c z t.mem h ∧
    t.mem.readLE z.sp 4=z.layer ∧ t.mem.readLE (z.sp-8) 8=c.left := by
  have hl := e.layer
  have hd := e.hi
  have lo := e.lo
  have := floor (h+1)
  have hr := (layout g).left
  rw [mt]
  constructor
  · rcases g with rfl|rfl|rfl
    all_goals
      simp [leftMem,Code.size,n16,n24,n32,Thash.u16,Thash.u24,Thash.u32,Keys.q16,Keys.q24,Keys.q32,
        Keys.Variant.n,Portable.b16,Portable.b24,Portable.b32]
      repeat' apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
  rcases g with rfl|rfl|rfl
  all_goals
    simp [Info,leftMem,Code.size,n16,n24,n32,Thash.u16,Thash.u24,Thash.u32,Keys.q16,Keys.q24,Keys.q32,
      Keys.Variant.n,Portable.b16,Portable.b24,Portable.b32]
    simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Nat.mod_eq_of_lt]
    all_goals simp

theorem children (g : known c) (ih : Correct c p h)
    (e : Env c z (h+1) s.mem) (cache : Seed.Cached s.mem z.seed c.size pk)
    (pc : s.rip=BitVec.ofNat 64 c.body) (r : In c z s i (h+1)) (f : fits i (h+1))
    (hh : h+1<2^32) (arg : s.mem.readLE (z.sp+c.frame) 4=z.layer) :
    ReachesRet image (BitVec.ofNat 64 c.right) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ tmp c z t i h ∧ MemFrame s.mem t.mem (work c z (h+1)) ∧
      Info c z t.mem h ∧ t.mem.readLE (z.sp+c.frame) 4=z.layer ∧
      outBytes t.mem (z.sp+c.children) c.size=outcome p c z s.mem pk (2*i) h ∧
      outBytes t.mem (z.sp+c.children+c.size) c.size=outcome p c z s.mem pk (2*i+1) h := by
  have l := layout g
  have hi := e.top
  have lo := e.lo
  have fl := floor (h+1)
  have ds := e.hi
  have sk := e.skAway
  have seed := e.pkLo
  have ff : c.frame=c.localSz+56 := rfl
  have en := l.kids
  have br := l.between
  have dt := l.dest
  have mn := l.pos
  have bound := f.children.2.lt
  refine chain ((branches g).1 z s i h pc r (by omega) (by omega) (by omega) bound hh e.layer
    (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨rt,at',t4,mt⟩
  obtain ⟨ft,info,a,ra⟩ := leftFacts g e hh mt
  refine chain (recurse l ih 0 (by decide) (e.pass ft (by simp;omega))
    (cache.pass ft (by simp;omega)) tp t4 rt f.children.1 (by omega) a ra l.left) ?_
  rintro u up ⟨u4,gu,fu,first⟩
  simp only [childFrame,Nat.zero_mul,Nat.add_zero] at fu first
  have j : MemFrame s.mem u.mem (work c z (h+1)) :=
    ft.trans fu (by simp [work];intros;omega)
  have eu := e.pass j (by simp [work];omega)
  refine chain ((branches g).2 z u i h up u4 (at'.pass gu) (by omega) hi bound (by omega)
    e.layer (eu.wr (by omega) (by omega)) ((j.readLE _ _ (by simp [work];omega)).trans arg)) ?_
  rintro y yp ⟨ry,ty,y4,my⟩
  have fy : MemFrame u.mem y.mem [(z.sp-8,z.sp+4)] := by
    rw [my]
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have hl := e.layer
  have ur := l.right
  have ay : y.mem.readLE z.sp 4=z.layer := by
    rw [my,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt hl]
  have retY : y.mem.readLE (z.sp-8) 8=c.right := by rw [my,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have jy : MemFrame s.mem y.mem (work c z (h+1)) := j.trans fy (by simp [work];intros;omega)
  refine (recurse l ih 1 (by decide) (e.pass jy (by simp [work];omega))
    (cache.pass jy (by simp [work];omega)) yp y4 ry f.children.2 (by omega) ay retY l.right).mono ?_
  rintro v ⟨v4,gv,fv,second⟩
  simp only [childFrame,Nat.one_mul] at fv second
  have all : MemFrame s.mem v.mem (work c z (h+1)) := jy.trans fv (by simp [work];intros;omega)
  have eu' := info.pass l fu (by simp <;> omega) (early g)
  have ey' := eu'.pass l fy (by simp <;> omega) (early g)
  refine ⟨v4,ty.pass gv,all,ey'.pass l fv (by simp <;> omega) (early g),
    (all.readLE _ _ (by simp [work];omega)).trans arg,?_,?_⟩
  · unfold outcome at first ⊢
    rw [bytes_frame fv _ _ (by simp <;> omega),bytes_frame fy _ _ (by simp;omega),first,
      bytes_frame ft _ _ (by simp;omega)]
  · unfold outcome at second ⊢
    rw [second,bytes_frame jy _ _ (by simp [work];omega)]

end Sha.Tree
end HarnessX86.Process
