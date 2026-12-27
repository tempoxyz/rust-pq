import HarnessX86.LPrepared
import HarnessX86.LJump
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

def reversed (r : Shape) (z : Args) (m : Memory) :=
  r.n≠16 → m.readLE (z.sp+(if r.n=24 then 16 else 32)) 8=revBytesNat 8 z.tree

structure Saved (r : Shape) (z : Args) (m : Memory) : Prop where
  book : Book r z m
  len : lengths r z m
  tr : reversed r z m

theorem Saved.pass (h : Real r) (b : Saved r z m) (f : MemFrame m m1 rs)
    (o : Outside (z.sp+8) (r.vec-8) rs) : Saved r z m1 := by
  have := (layout h).apart
  refine ⟨b.book.pass f (o.of_sub (by omega) (by omega)) (o.of_sub (by omega) (by omega)),
    lengths.pass h b.len f o,?_⟩
  intro w
  have := (positions h).2 w
  exact (f.readLE _ _ (o.of_sub (by omega) (by omega))).trans (b.tr w)

theorem save (h : Real r) (b : Book r z m) (len : lengths r z m) :
    let t := saveTree r z m
    MemFrame m t [(z.sp+8,z.sp+r.vec)] ∧ Saved r z t := by
  intro t
  by_cases n : r.n=16
  · rw [show t=m by simp [t,saveTree,n]]
    exact ⟨MemFrame.refl _ _,b,len,fun k => False.elim (k n)⟩
  have p := (positions h).2 n
  have ne : (if r.n=24 then 32 else 16 : Nat)+8≤(if r.n=24 then 16 else 32) ∨
      (if r.n=24 then 16 else 32 : Nat)+8≤(if r.n=24 then 32 else 16) := by split <;> decide
  have f : MemFrame m t [(z.sp+(if r.n=24 then 16 else 32),z.sp+(if r.n=24 then 16 else 32)+8)] := by
    dsimp only [t,saveTree];rw [ite_eq_right n];exact memFrame_writeLE' _ _ _ _
  refine ⟨f.mono (by simp;intros;omega),b.pass f (by simp;omega) (by simp;omega),
    fun nz => (f.readLE _ _ (by simp;omega)).trans (len nz),fun _ => ?_⟩
  dsimp only [t,saveTree]
  rw [ite_eq_right n,readLE_writeLE_self,Nat.mod_eq_of_lt (rev_bound 8 z.tree)]

def transformed (r : Shape) (z : Args) (m : Memory) (pk : Bytes) (ds : List Nat) :=
  ∀ j,j<r.l → outBytes m (here r z j) 64=
    Portable.transform (Seed.short pk r.n) r.n (piece r z m j) ds[j]! 15

theorem origin_eq (l : Layout r) (e : Env r z m pk) (f : MemFrame m m1 (work r z)) (hj : j<r.l) :
    piece r z m1 j=piece r z m j := by
  have := (scaled l e.height.2 hj).2
  unfold piece
  rw [bytes_frame f _ _ ((e.sigOut l).of_sub (by unfold source;omega) (by unfold source;omega))]

theorem chunkFrame (l : Layout r) (hi : i<r.l) (f : MemFrame m m1 rs)
    (o : Outside (z.sp+r.buf) 4288 rs) :
    outBytes m1 (here r z i) 64=outBytes m (here r z i) 64 := by
  have cap : r.l≤67 := l.known.shape.cap
  exact bytes_frame f _ _ (o.of_sub (by unfold here;omega) (by unfold here;omega))

end Sha.Recover
end HarnessX86.Process
