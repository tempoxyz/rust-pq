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

structure Book (v : S) (z : Args) (m : Memory) : Prop where
  sk : outBytes m (z.sp+v.sk) v.n = z.sk
  pk : outBytes m (z.sp+v.pk) v.n = z.pk
  t : m.readLE (z.sp+v.ad2) 8 = z.tree
  kind : m.readLE (z.sp+v.ad2+8) 8 = 0x300000000
  kp : m.readLE (z.sp+v.ad2+16) 4 = z.kp
  k : m.readLE (z.sp+v.k) 8 = z.k
  a : m.readLE (z.sp+v.a) 8 = z.a
  a4 : m.readLE (z.sp+v.a4) 4 = z.a
  md : m.readLE (z.sp+v.md) 8 = z.md

structure Ready (v : S) (z : Args) (m : Memory) : Prop where
  lo : bssEnd+4096 ≤ z.sp
  hi : z.sp+v.save ≤ 2^47
  al : z.sp%16=0
  a : 0 < z.a ∧ z.a ≤ 14
  k : 0 < z.k ∧ z.k ≤ 35
  stack : m.accessible (z.sp-4096) (4096+v.save) true
  tables : Tables m
  book : Book v z m
  values : Values m z.ptr z.ds
  len : z.ds.length = z.k
  small : ∀ x ∈ z.ds, x < 2^z.a
  below : z.ptr+4*z.k ≤ Arena.base+z.origin
  bound : Arena.base+z.origin ≤ cursor
  read : m.accessible z.ptr (4*z.k) false
  tree : z.tree < 2^64
  kp : z.kp < 2^32

structure Env (v : S) (z : Args) (m : Memory) : Prop extends Ready v z m where
  pointer : m.readLE (z.sp+v.dp) 8 = z.ptr
  treeSlot : m.readLE (z.sp+v.tree) 8 = z.tree
  leafSlot : m.readLE (z.sp+v.leaf) 4 = z.kp
  nilSlot : m.readLE (z.sp+v.zero) 4 = 0

theorem Ready.wr (e : Ready v z m) (l : z.sp-4096 ≤ x) (h : x+y ≤ z.sp+v.save) :
    m.accessible x y true :=
  accessible_mono _ e.stack l (by omega)

theorem Ready.rd (e : Ready v z m) (l : z.sp-4096 ≤ x) (h : x+y ≤ z.sp+v.save) :
    m.accessible x y false := accessible_read_of_write _ (e.wr l h)

theorem Ready.slice (e : Ready v z m) (l : z.sp ≤ x) (h : x+y ≤ z.sp+v.save) :
    Hash.Slice m z.sp x y := ⟨Nat.le_trans h e.hi,Or.inr l,e.rd (by omega) h⟩

theorem smaller (b : MemFrame m m1 (localArea v sp)) : MemFrame m m1 (area v sp origin) :=
  b.mono (by simp [area])

theorem Env.pass (e : Env v z m) (g : Layout v) (b : MemFrame m m1 (area v z.sp z.origin))
    (r : m1.regions=m.regions) : Env v z m1 := by
  have lo := e.lo
  obtain ⟨sk,pk,a,k,w,d,md,ptr,t,l,zr⟩ := g.fixed z.sp z.origin lo
  have := Append.consts.2.2.1
  have := e.below
  have := e.bound
  have := e.len
  have base : 0x200000+0x27db0 ≤ Arena.base := by decide
  have u := e.book
  exact ⟨⟨e.lo,e.hi,e.al,e.a,e.k,(b.accessible _ _ _).trans e.stack,
    e.tables.frame b r (by simp [area,localArea];omega),
    ⟨(bytes_frame b _ _ sk).trans u.sk,(bytes_frame b _ _ pk).trans u.pk,
      (b.readLE _ _ (a.of_sub (by omega) (by omega))).trans u.t,
      (b.readLE _ _ (a.of_sub (by omega) (by omega))).trans u.kind,
      (b.readLE _ _ (a.of_sub (by omega) (by omega))).trans u.kp,
      (b.readLE _ _ k).trans u.k,(b.readLE _ _ w).trans u.a,
      (b.readLE _ _ d).trans u.a4,(b.readLE _ _ md).trans u.md⟩,
    e.values.pass b (by simp [area,localArea];omega),e.len,e.small,e.below,e.bound,
    (b.accessible _ _ _).trans e.read,e.tree,e.kp⟩,
    (b.readLE _ _ ptr).trans e.pointer,(b.readLE _ _ t).trans e.treeSlot,
    (b.readLE _ _ l).trans e.leafSlot,(b.readLE _ _ zr).trans e.nilSlot⟩

abbrev Buffer (v : S) (z : Args) (m : Memory) (ptr cap off : Nat) (xs : Bytes) :=
  Append.Held m (z.sp+v.vec) z.origin 0 ptr cap off xs

theorem bufferPass (g : Layout v) (lo : bssEnd+4096 ≤ z.sp)
    (b : Buffer v z m ptr cap off xs) (f : MemFrame m m1 (localArea v z.sp)) :
    Buffer v z m1 ptr cap off xs := by
  obtain ⟨bot,_,top,_⟩ := Append.consts
  have := b.pool.free
  have : Arena.base+limit=cursor := rfl
  refine b.pass f (g.sep _) ?_ (b.pool.pass f (by simp [localArea];omega) (by simp [localArea];omega))
  intro h
  obtain ⟨_,_,h1⟩ := b.vec.right b.pool h
  have := b.vec.fits
  simp [localArea];omega

def Track (v : S) (z : Args) (s : State) :=
  s.regs 15 = BitVec.ofNat 64 z.tree ∧ (v.n=24 → s.regs 13 = BitVec.ofNat 64 z.a)
def Tag (v : S) (s : State) (i : Nat) :=
  v.n≠24 → s.regs v.hold = BitVec.ofNat 64 i
def Spill (v : S) (z : Args) (m : Memory) (i : Nat) :=
  v.n=24 → m.readLE (z.sp+v.stash) 8 = i
def Regs (v : S) (z : Args) (s : State) (ptr len : Nat) :=
  s.regs 4 = BitVec.ofNat 64 z.sp ∧ s.regs 3 = BitVec.ofNat 64 len ∧
  s.regs v.secret.pr = BitVec.ofNat 64 ptr ∧ Track v z s
def Counters (v : S) (z : Args) (s : State) (i j : Nat) :=
  Tag v s i ∧ s.regs v.jr = BitVec.ofNat 64 j ∧ s.regs v.down = BitVec.ofNat 64 (z.a-j)
def Row (v : S) (z : Args) (s : State) (i ptr len : Nat) :=
  Regs v z s ptr len ∧ s.regs 2 = BitVec.ofNat 64 i
def reload (v : S) (z : Args) (s : State) := v.n≠16 → s.regs 9 = BitVec.ofNat 64 z.md

end SignF
end HarnessX86.Process
