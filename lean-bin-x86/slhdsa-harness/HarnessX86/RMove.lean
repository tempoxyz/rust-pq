import HarnessX86.RParent
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}
def Latch (r : R) : Prop :=
  ∀ (s : State) (z : Args) (i j : Nat), s.rip = BitVec.ofNat 64 r.after →
    s.regs 4 = BitVec.ofNat 64 z.sp → pending r z s i j → i < z.hp → z.hp ≤ 9 → j < 2^32 →
    z.sig+r.sigLen z.hp ≤ 2^47 → z.sp%16=0 → z.sp+r.frame ≤ 2^47 →
    s.mem.accessible z.sp r.frame true →
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then r.finish else r.climb)) s fun t =>
      walk r z t (i+1) (j/2) ∧ t.mem = copyMem s.mem (z.sp+r.tmp) (z.sp+r.buffer) r.n


def signature (r : R) (z : Args) (m : Memory) := outBytes m z.sig (r.sigLen z.hp)
def auth (r : R) (z : Args) (m : Memory) := outBytes m (z.sig+r.count*r.n) (z.hp*r.n)

theorem sibEq (p : Spec.Params) (d : Profile r p) (h : i < z.hp) :
    outBytes m (sibling r z i) r.n = Spec.block p (auth r z m) i := by
  have k := Nat.mul_le_mul_right r.n h
  rw [Nat.succ_mul] at k
  rw [Spec.block,d.width,auth,← Arena.out_drop _ _ _ _ (by omega),← Arena.out_take _ _ _ _ (by omega)]
  rfl

theorem cacheOK (g : WalkLayout r) (s : StableSlots r z m)
    (e : Space r z m) (sep : z.sig+r.sigLen z.hp ≤ z.sp-1024 ∨ z.sp+r.frame+20 ≤ z.sig)
    (rd : m.accessible z.sig (r.sigLen z.hp) false) (top : z.sig+r.sigLen z.hp ≤ 2^47) (ht : z.hp ≤ 9) :
    PathEnv r z (cache r m z) ∧ MemFrame m (cache r m z) (stackPart r z.sp) ∧
      outBytes (cache r m z) (z.sp+r.tmp) r.n = outBytes m (z.sp+r.tmp) r.n := by
  have fr : r.frame=r.acc+264 := rfl
  unfold cache;split
  next h =>
    have b := (g.dis z.sp).2.2 h
    have f : MemFrame m (m.writeLE (z.sp+48) 8 (z.sig+1224)) [(z.sp+48,z.sp+56)] :=
      memFrame_writeLE' _ _ _ _
    have ff : MemFrame m (m.writeLE (z.sp+48) 8 (z.sig+1224)) (stackPart r z.sp) :=
      f.mono (by simp [stackPart];intros;omega)
    refine ⟨⟨e.inner (innerStack (off:=0) ff) rfl,s.pts.pass f (by simp <;> omega),(f.readLE _ _ b.2.1).trans s.book.dst,
      (f.readLE _ _ b.2.2.1).trans s.book.len,fun _ => ?_,sep,(f.accessible _ _ _).trans rd,top,ht⟩,
      ff,bytes_frame f _ _ b.2.2.2⟩
    rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  next h =>
    exact ⟨⟨e,s.pts,s.book.dst,s.book.len,fun he => (h he).elim,sep,rd,top,ht⟩,MemFrame.refl _ _,rfl⟩

structure Path (r : R) : Prop where
  lay : Layout r
  geo : WalkLayout r
  up : Ascend r
  child : Child r
  next : Latch r

theorem Path.one (c : Path r) (e : PathEnv r z s.mem)
    (pc : s.rip = BitVec.ofNat 64 r.climb) (v : walk r z s i j)
    (hi : i < z.hp) (hj : j < 2^32) (p : Spec.Params) (prof : Profile r p) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then r.finish else r.climb)) s fun t =>
      walk r z t (i+1) (j/2) ∧ MemFrame s.mem t.mem (trail r z.sp) ∧
      outBytes t.mem (z.sp+r.tmp) r.n =
        Spec.H p (seedBytes r z s.mem) {treeAdr z with word2:=i+1,word3:=j/2}
          (Auth.pair j (outBytes s.mem (z.sp+r.tmp) r.n) (Spec.block p (auth r z s.mem) i)) := by
  have u := e.space
  have h := u.hi
  refine chain (enterParent c.geo c.lay c.child e pc v hi hj p prof) ?_
  rintro t tp ⟨t4,pt,ft,val⟩
  refine (c.next t z i j tp t4 pt hi e.limit hj e.top u.align (by omega)
    ((ft.accessible _ _ _).trans (u.wr (by omega) (by omega)))).mono ?_
  rintro w ⟨v,mw⟩
  rw [mw,copy_out,val,sibEq p prof hi]
  exact ⟨v,ft.trans (copy_frame ..) (by simp [trail];intros;omega),rfl⟩

end Recovery
end HarnessX86.Process
