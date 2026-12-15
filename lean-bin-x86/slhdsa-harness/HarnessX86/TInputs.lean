import HarnessX86.TSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {out src n : Nat}

theorem inSize (c : Code v) (pr : Verify.Profile v.s.v p) :
    v.r.sigLen p.hp = p.xmssSigBytes := pr.len c.dims

theorem inputs (c : Code v) (pr : Verify.Profile v.s.v p) (e : Meta v z.sp out p pk sk m)
    (live : Live z p) (pool : Pool m off) (budget : off+3072≤limit)
    (start : Arena.base≤ptr) (last : ptr+p.xmssSigBytes≤Arena.base+off) :
    Recovery.Inputs v.r (v.args z ptr p.hp) m off (z.sp+v.msg) := by
  have lo := e.space.lo
  have hi := e.space.hi
  have al := e.space.al
  have room : v.r.frame≤896 := c.dims.room.1
  have align : v.r.frame%16=0 := c.dims.aligned.1
  have w := c.layout.width.2.1
  have := c.layout.stack
  have := c.places.size
  have := Append.consts
  have := pool.free
  have := live.hi
  have := pr.valid.d_le
  have hlen := inSize c pr
  refine ⟨⟨?_,?_,?_,?_,?_,e.space.wr ?_ ?_,e.space.rd ?_ ?_,?_,live.tree,live.small pr,e.space.tables⟩,
    pool,budget,⟨pr.valid.hp_pos,pr.valid.hp_le⟩,?_,?_,e.space.wr ?_ ?_,?_,?_,?_,pool.rd ?_ ?_,?_,?_,
    e.space.rd ?_ ?_⟩ <;> (try dsimp only [Recovery.Away,H.args]) <;> omega

def pushedArgs (sp : Nat) := [(sp-40,sp)]

theorem stackArgs (c : Code v) (lo : 40≤z.sp) (top : z.sp+v.s.save≤2^47) (lay : z.layer<22)
    (tree : z.tree<2^64) (mt : m1=argsMem v z m) :
    MemFrame m m1 (pushedArgs z.sp) ∧ m1.readLE (z.sp-40) 8=v.ret ∧
    m1.readLE (z.sp-32) 8=z.sp+v.s.pk ∧ m1.readLE (z.sp-24) 8=z.tree ∧
    m1.readLE (z.sp-16) 4=z.layer := by
  have := c.places.size
  have := c.layout.ret
  rw [mt];unfold argsMem
  refine ⟨?_,?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [pushedArgs] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
                 | rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
    all_goals (try simp only [Nat.sub_self,Nat.pow_zero,Nat.div_one]) <;> omega

def signed (z : Args) (p : Spec.Params) (md sk pk : Bytes) := SignTree.sig z p md sk pk
def node (z : Args) (p : Spec.Params) (md sk pk : Bytes) :=
  Spec.xmssPkFromSig p z.kp (signed z p md sk pk) md pk (SignTree.ad z)
def value (z : Args) (p : Spec.Params) (md sk pk : Bytes) :=
  if z.layer+1=p.d then md else node z p md sk pk

theorem same (v : H) (ptr : Nat) :
    Spec.xmssPkFromSig p z.kp (signed z p md sk pk) md pk (v.args z ptr p.hp).address =
    node z p md sk pk := by
  unfold node Spec.xmssPkFromSig
  rfl

structure Before (v : H) (z : Args) (s : State) (p : Spec.Params) (out off ptr : Nat) (md pk sk : Bytes) : Prop where
  data : Meta v z.sp out p pk sk s.mem
  pool : Pool s.mem off
  budget : off+3072≤limit
  start : Arena.base≤ptr
  last : ptr+p.xmssSigBytes≤Arena.base+off
  sig : outBytes s.mem ptr p.xmssSigBytes=signed z p md sk pk
  msg : outBytes s.mem (z.sp+v.msg) v.n=md
  leaf : s.mem.readLE (z.sp+v.c.leaf) 8=z.kp
  layer : s.mem.readLE (z.sp+v.c.layer) 8=z.layer

theorem Before.pass (c : Code v) (e : Before v z s p out off ptr md pk sk)
    (f : MemFrame s.mem t.mem (pushedArgs z.sp)) (rt : t.mem.regions=s.mem.regions) :
    Before v z t p out off ptr md pk sk := by
  have := e.data.space.lo
  have := Append.consts
  have := e.last
  have := e.pool.free
  have g : MemFrame s.mem t.mem (changes v z.sp off) :=
    f.mono (by
      rintro a n ⟨b,_⟩
      have b1 : a+n≤z.sp-4096 ∨ z.sp≤a := b
      simp [pushedArgs];omega)
  refine ⟨e.data.pass c.places g rt,e.pool.pass f (by simp [pushedArgs];omega) (by simp [pushedArgs];omega),
    e.budget,e.start,e.last,(bytes_frame f _ _ (by simp [pushedArgs];omega)).trans e.sig,
    (bytes_frame f _ _ (by simp [pushedArgs] <;> omega)).trans e.msg,?_,?_⟩
  · exact (f.readLE _ _ (by simp [pushedArgs] <;> omega)).trans e.leaf
  · exact (f.readLE _ _ (by simp [pushedArgs] <;> omega)).trans e.layer

end SignHT
end HarnessX86.Process
