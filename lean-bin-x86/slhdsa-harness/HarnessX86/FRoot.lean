import HarnessX86.FLeaf
import HarnessX86.FClimb
import HarnessX86.FAdvance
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

def rootVal (f : F) (p : Spec.Params) (z : Args) (m : Memory) (ds : List Nat) (i : Nat) :=
  let j := index i z.a ds[i]!
  Spec.climb p (leafVal f p z m i j) ds[i]! j (trail f z m (offset i z.a+1)) z.a
    (outBytes m z.seed f.n) z.address

theorem Tip.root (c : Tip f) (advance : Advance f)
    (v : Env f z s.mem ptr ds) (h : AtHead f z s i)
    (pc : s.rip = BitVec.ofNat 64 f.head) (il : i < z.k) (prof : Profile f p z) :
    ReachesRet image (BitVec.ofNat 64 f.preFold) s fun t =>
      Core f z t ∧ MemFrame s.mem t.mem (nodeAreas f z.sp) ∧ t.mem.readLE (z.sp+f.idx) 8 = i ∧
      outBytes t.mem (z.sp+f.x) f.n = rootVal f p z s.mem ds i := by
  have g := c.path.layout
  have pl := c.path.places
  have := v.space.hi
  have := v.space.lo
  have := v.space.a
  have := g.low
  have := g.along
  have := g.between
  have := g.above
  have := c.idx
  have fr : f.frame = f.acc+264 := rfl
  obtain ⟨lim,k,_⟩ := cut v.space il
  let b := offset i z.a
  refine bind (c.hashLeaf v h pc il prof) ?_
  rintro t tp tr ⟨⟨t15,ct,idx,start⟩,ft,out⟩
  refine bind (advance t z.sp z.a b tp ct.stack ct.height v.space.a.1 v.space.a.2 k (by omega)
    ((ft.accessible _ _ _).trans (v.space.wr (by omega) (by omega))) start) ?_
  rintro u up ru ⟨su,u4,uH,mu⟩
  have fu : MemFrame t.mem u.mem [(z.sp+40,z.sp+48)] := by rw [mu];exact memFrame_writeLE' ..
  have f0 := ft.trans fu (rs'' := nodeAreas f z.sp)
    (fun _ _ o => ⟨o,⟨o.2.1,trivial⟩⟩)
  have f1 : MemFrame s.mem u.mem (rowAreas f z.sp) := f0.mono (fun _ _ o => o.2)
  have rt : u.mem.regions = s.mem.regions := ru.trans tr
  have u14 : u.regs 15 = BitVec.ofNat 64 (index i z.a ds[i]!) := su.r15.trans t15
  have cu := ct.saved g su (u4.trans ct.stack)
  have vu := v.pass g pl f1 rt
  have du : Walk f z u.mem (b+1) := by
    refine ⟨vu.space,vu.book.fixed,?_,vu.book.h,vu.book.table.sig,vu.book.table.len,lim⟩
    rw [mu,readLE_writeLE_self,Nat.mod_eq_of_lt (by unfold b;omega)]
  have climb := c.path.climb du cu up uH u14 (v.digit il).1 prof ds[i]!
    (fun r h => localParity z.a r ds[i]! i h) z.a (Nat.le_refl _)
  simp only [ite_true] at climb
  refine climb.mono ?_
  rintro w ⟨cw,_,_,fw,vw⟩
  have shot := wideRows g pl f1
  have := v.space.seedAway
  have := v.space.sigAway
  have full := v.space.enough
  unfold F.total at full
  have cut' := Nat.mul_le_mul_right f.n lim
  rw [Nat.add_mul] at cut'
  have auth0 : trail f z u.mem (b+1) = trail f z s.mem (b+1) := by
    exact bytes_frame shot _ _ (by simp [work];unfold b;omega)
  have preset := (fu.readLE (z.sp+f.idx) 8 (by simp;omega)).trans idx
  refine ⟨cw,f0.trans fw (fun _ _ o => ⟨o,o.2.2.2⟩),
    (fw.readLE _ _ (pl.root z.sp).2).trans preset,?_⟩
  rw [vw,auth0,bytes_frame fu _ _ (by simp;omega),out,bytes_frame shot _ _ (by simp [work];omega)]
  rfl

end Forest
end HarnessX86.Process
