import HarnessX86.FState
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

structure Table (f : F) (z : Args) (m : Memory) (ptr : Nat) : Prop where
  layer : m.readLE (z.sp+24) 4 = z.layer
  kp : m.readLE (z.sp+20) 4 = z.kp
  typ : m.readLE (z.sp+52) 4 = 3
  bits : m.readLE (z.sp+56) 4 = z.a
  pointer : m.readLE (z.sp+f.dp) 8 = ptr
  tree : m.readLE (z.sp+f.tree) 8 = z.tree
  len : m.readLE (z.sp+f.len) 8 = z.len
  sig : m.readLE (z.sp+f.sig) 8 = z.sig
  stride : m.readLE (z.sp+f.stride) 8 = z.a+1

structure Book (f : F) (z : Args) (m : Memory) (ptr : Nat) : Prop where
  table : Table f z m ptr
  fixed : Fixed f z m
  d : m.readLE (z.sp+f.d) 8 = z.d
  h : m.readLE (z.sp+f.a) 8 = z.a
  num : m.readLE (z.sp+f.num) 8 = z.k

structure Env (f : F) (z : Args) (m : Memory) (ptr : Nat) (ds : List Nat) : Prop where
  space : Space f z m
  book : Book f z m ptr
  values : Values m ptr ds
  len : ds.length = z.k
  small : ∀ x ∈ ds, x < 2^z.a
  below : ptr+4*z.k ≤ cursor
  read : m.accessible ptr (4*z.k) false

theorem Env.pass (v : Env f z m ptr ds) (g : Layout f) (o : Places f)
    (b : MemFrame m m1 (rowAreas f z.sp)) (r : m1.regions = m.regions) :
    Env f z m1 ptr ds := by
  have lo := v.space.lo
  have := BaseB.bot.2.2
  have := v.below
  have := v.len
  have ft := wideRows g o b
  obtain ⟨hd,ha,hs,hl,hk,hp,ht,hbe,hu,h16,h52⟩ := o.table z.sp
  have w := v.book.table
  exact ⟨v.space.worked ft r,
    ⟨⟨(b.readLE _ _ (h16.of_sub (by omega) (by omega))).trans w.layer,
      (b.readLE _ _ (h16.of_sub (by omega) (by omega))).trans w.kp,
      (b.readLE _ _ (h52.of_sub (by omega) (by omega))).trans w.typ,
      (b.readLE _ _ (h52.of_sub (by omega) (by omega))).trans w.bits,
      (b.readLE _ _ hp).trans w.pointer,(b.readLE _ _ ht).trans w.tree,
      (b.readLE _ _ hl).trans w.len,(b.readLE _ _ hs).trans w.sig,(b.readLE _ _ hu).trans w.stride⟩,
    fixedPass v.book.fixed b (h16.of_sub (by omega) (by omega)) hbe,
    (b.readLE _ _ hd).trans v.book.d,(b.readLE _ _ ha).trans v.book.h,(b.readLE _ _ hk).trans v.book.num⟩,
    v.values.pass ft (by simp [work];omega),v.len,v.small,v.below,(ft.accessible _ _ _).trans v.read⟩

def index (i a d : Nat) := i*2^a+d
def offset (i a : Nat) := i*(a+1)

theorem indexBound (a i d : Nat) (ha : a ≤ 14) (hi : i < 35) (hd : d < 2^a) : index i a d < 2^32 := by
  have := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have := Nat.pow_le_pow_right (by decide : 0<2) ha
  unfold index;omega

theorem cut (e : Space f z m) (h : i < z.k) :
    offset i z.a + 1 + z.a ≤ z.k*(z.a+1) ∧ offset i z.a < 525 ∧
      offset i z.a*f.n+f.n ≤ z.len := by
  have hi := Nat.mul_le_mul_right (z.a+1) h
  rw [Nat.succ_mul] at hi
  have small := e.small
  have hd := e.enough
  unfold F.total at hd
  unfold offset
  have lim := Nat.mul_le_mul_right f.n (show i*(z.a+1)+1 ≤ z.k*(z.a+1) by omega)
  rw [Nat.succ_mul] at lim
  omega

end Forest
end HarnessX86.Process
