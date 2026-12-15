import HarnessX86.TGaps
import HarnessX86.TBranch
import HarnessX86.TMove
import HarnessX86.TConcat
import HarnessX86.TAdvance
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

structure Meta (v : H) (sp out : Nat) (p : Spec.Params) (pk sk : Bytes) (m : Memory) : Prop where
  space : SignF.Space v.s sp m
  hp : m.readLE (sp+v.s.hp) 8=p.hp
  depth : m.readLE (sp+v.depth) 4=p.d
  shift : m.readLE (sp+v.s.shift) 8=p.hp
  mask : m.readLE (sp+v.mask) 8=2^p.hp-1
  output : m.readLE (sp+v.s.out) 8=out
  pk : outBytes m (sp+v.s.pk) v.n=pk
  sk : outBytes m (sp+v.s.sk) v.n=sk

structure Live (z : Args) (p : Spec.Params) : Prop where
  hi : z.layer<p.d
  tree : z.tree<2^64
  kp : z.kp<2^p.hp

theorem Live.step (h : Live z p) (more : z.layer+1<p.d) : Live (next z p.hp) p :=
  ⟨more,Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) h.tree,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem Live.small (h : Live z p) (pr : Verify.Profile v.s.v p) : z.kp<2^32 :=
  Nat.lt_of_lt_of_le h.kp (Nat.pow_le_pow_right (by decide) (Nat.le_trans pr.valid.hp_le (by decide)))

theorem Meta.pass (h : Meta v sp out p pk sk m) (g : Places v)
    (f : MemFrame m m1 (changes v sp origin)) (rt : m1.regions=m.regions) :
    Meta v sp out p pk sk m1 := by
  have lo := h.space.lo
  have : 0x200000+0x27db0 ≤ Arena.base := by decide
  have := Append.consts
  obtain ⟨⟨a,b,c,d,o,p0,s0⟩,_⟩ := g.whole sp origin lo
  exact ⟨h.space.pass f rt (g.span _ _ _ _ (.inl (by omega)) (.inl (by omega))),
    (f.readLE _ _ a).trans h.hp,(f.readLE _ _ b).trans h.depth,
    (f.readLE _ _ c).trans h.shift,(f.readLE _ _ d).trans h.mask,
    (f.readLE _ _ o).trans h.output,(bytes_frame f _ _ p0).trans h.pk,
    (bytes_frame f _ _ s0).trans h.sk⟩

theorem joinLayer (f : MemFrame m m1 (SignTree.changes v.w sp origin))
    (a : MemFrame m1 m2 (roads v sp origin)) : MemFrame m m2 (changes v sp origin) := by
  refine f.trans a ?_
  rintro x k ⟨below,p,q,lf,vec,cache,rest⟩
  have h : x+k≤sp-4096 ∨ sp≤x := below
  exact ⟨rest,below,p,q,lf,by omega,vec,cache,rest.2.2.2.1,trivial⟩

theorem treePart (f : MemFrame m m1 (SignTree.changes v.w sp origin)) :
    MemFrame m m1 (changes v sp origin) := f.mono (fun _ _ o => o.2.2.2.2.2.2)

theorem cover (f : MemFrame m m1 (recoveryArea v sp off)) (h : origin≤off) :
    MemFrame m m1 (roads v sp origin) := f.mono (by simp [roads,recoveryArea,growArea];intros;omega)

theorem extended (f : MemFrame m m1 (roads v sp origin)) :
    MemFrame m m1 (changes v sp origin) := f.mono (by
  rintro x n ⟨a,b,c,d,p,q,z⟩
  have b0 : x+n≤sp-4096 ∨ sp≤x := a
  exact ⟨a,b,c,d,by omega,p,q,z.2.2.2.1,trivial⟩)

structure Engine (v : H) : Prop extends Code v where
  test : Decide v
  launch : Launch v
  resume : Resume v
  skip : Skip v
  restore : Restore v
  append : Concat v
  advance : Advance v

theorem engine16 : Engine h16 :=
  ⟨code16,decide16,launch16,resume16,skip16,restore16,concat16,advance16⟩
theorem engine24 : Engine h24 :=
  ⟨code24,decide24,launch24,resume24,skip24,restore24,concat24,advance24⟩
theorem engine32 : Engine h32 :=
  ⟨code32,decide32,launch32,resume32,skip32,restore32,concat32,advance32⟩

end SignHT
end HarnessX86.Process
