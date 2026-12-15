import HarnessX86.TInit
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

structure BeforeHT (v : H) (sp out : Nat) (p : Spec.Params) (pk sk : Bytes) (m : Memory) : Prop where
  space : SignF.Space v.s sp m
  hp : m.readLE (sp+v.s.hp) 8=p.hp
  shift : m.readLE (sp+v.s.shift) 8=p.hp
  mask : m.readLE (sp+v.mask) 8=2^p.hp-1
  output : m.readLE (sp+v.s.out) 8=out
  pk : outBytes m (sp+v.s.pk) v.n=pk
  sk : outBytes m (sp+v.s.sk) v.n=sk

theorem BeforeHT.load (e : BeforeHT v sp out p pk sk m)
    (l : Init v) (f : MemFrame m m1 (setupArea v sp)) (rt : m1.regions=m.regions)
    (dep : m1.readLE (sp+v.depth) 4=p.d) : Meta v sp out p pk sk m1 := by
  obtain ⟨h,a,b,o,_,kp,ks⟩ := l.before sp
  have lo := e.space.lo
  have : 0x200000+0x27db0 ≤ bssEnd := by decide
  exact ⟨e.space.pass f rt (by simp [setupArea,extra];split <;> simp <;> omega),
    (f.readLE _ _ h).trans e.hp,dep,(f.readLE _ _ a).trans e.shift,(f.readLE _ _ b).trans e.mask,
    (f.readLE _ _ o).trans e.output,(bytes_frame f _ _ kp).trans e.pk,(bytes_frame f _ _ ks).trans e.sk⟩

def allWrites (v : H) (sp origin : Nat) := setupArea v sp ++ changes v sp origin

theorem outside (c : Code v) (a : Init v)
    (f : MemFrame m m1 (allWrites v sp origin)) : MemFrame m m1
      [(sp-4096,sp+v.s.save),(Arena.base+origin,cursor+8)] := by
  have := c.layout.stack
  have := c.layout.depth
  have := a.top
  refine f.mono ?_
  intro x n h
  simp at h
  rw [allWrites,Janus.outside_append]
  exact ⟨by simp [setupArea,extra];split <;> simp <;> omega,c.places.span _ _ _ _ h.1 h.2⟩

theorem span (c : Code v) (a : Init v) (lo : bssEnd+4096≤sp)
    (f : MemFrame m m1 (allWrites v sp origin)) :
    m1.readLE (sp+v.s.out) 8=m.readLE (sp+v.s.out) 8 ∧
    outBytes m1 (sp+v.s.r) v.n=outBytes m (sp+v.s.r) v.n := by
  obtain ⟨_,_,_,out0,r,_⟩ := a.before sp
  obtain ⟨⟨_,_,_,_,out1,_⟩,_,r1⟩ := c.places.whole sp origin lo
  exact ⟨f.readLE _ _ (by rw [allWrites,Janus.outside_append];exact ⟨out0,out1⟩),
    bytes_frame f _ _ (by rw [allWrites,Janus.outside_append];exact ⟨r,r1⟩)⟩

variable {q : SignF.Input}

def InputBytes (q : SignF.Input) (p : Spec.Params) :=
  Spec.htSign p (q.root p) q.sk q.pk q.tree q.kp

theorem totalSize (c : Code v) (pr : Verify.Profile v.s.v p) :
    (InputBytes q p).length=p.d*p.xmssSigBytes :=
  walkLength (md:=q.root p) (T:=q.tree) (L:=q.kp) (sk:=q.sk) (pk:=q.pk) (k:=p.d) c pr

structure Tail (v : H) : Prop where
  proof : Engine v
  setup : Init v

theorem tail16 : Tail h16 := ⟨engine16,init16⟩
theorem tail24 : Tail h24 := ⟨engine24,init24⟩
theorem tail32 : Tail h32 := ⟨engine32,init32⟩

structure Result (v : H) (q : SignF.Input) (p : Spec.Params) (s : State) (origin src : Nat) : Prop where
  sp : s.regs 4=BitVec.ofNat 64 q.sp
  len : s.regs 3=BitVec.ofNat 64 p.forsSigBytes
  fs : s.mem.readLE (q.sp+v.fs) 8=src
  old : s.regs v.old=BitVec.ofNat 64 (p.d*p.xmssSigBytes)
  out : v.n=32 → s.regs 5=BitVec.ofNat 64 q.out
  vec : Owned v q.sp origin (16000*p.d) s.mem (InputBytes q p)

/-- Algorithm 12 from the return of FORS recovery to the start of the
three-way concatenation. No correctness assumption on the input SK. -/
theorem Tail.correct (c : Tail v) (pr : Verify.Profile v.s.v p)
    (e : BeforeHT v q.sp q.out p q.pk q.sk s.mem) (par : Verify.Params s.mem q.par p)
    (pc : s.rip=BitVec.ofNat 64 v.s.ht) (res : SignF.Result v.s q p s src origin)
    (tree : q.tree<2^64) (kp : q.kp<2^p.hp) (budget : origin+560000≤limit) :
    ReachesRet image (BitVec.ofNat 64 v.done) s fun t =>
      MemFrame s.mem t.mem (allWrites v q.sp origin) ∧ Result v q p t origin src := by
  have b := c.proof
  have init := c.setup
  have lo := e.space.lo
  have := res.top
  have := res.pool.free
  have := Append.consts
  have := pr.valid.hp_le
  have := par.top
  have w := b.layout.width.2.2
  have := pr.valid.d_ge
  have := pr.valid.d_le
  have pt : src<2^47 := by omega
  refine bind (init.enter s q.sp q.par q.tree q.kp p.d src p.forsSigBytes q.out pc res.stack res.regs
    (by omega) e.space.al e.space.hi (by omega)
    (Nat.lt_of_lt_of_le kp (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
    pr.valid.d_le pt (e.space.wr (by omega) (by omega)) par.read par.fixed.depth) ?_
  rintro t tp rt ⟨input,t3,mt⟩
  have fs : v.n=32 → s.mem.readLE (q.sp+v.fs) 8=src := by
    intro eq
    rw [← init.saved eq];exact res.spill (w.symm.trans eq)
  obtain ⟨ft,empty,dep,ptr0,val⟩ := init.facts mt lo pr.valid.d_le res.pool pt fs
  rw [w,res.key,← w] at val
  have et := e.load init ft rt dep
  have bound := pr.form
  unfold Verify.V.total at bound
  have := pr.bound
  have walk := b.walkAll pr et (by omega) tp input tree kp val empty p.d (Nat.le_refl _)
  rw [ite_eq_left rfl] at walk
  refine walk.mono ?_
  rintro u ⟨u3,fu,atU⟩
  obtain ⟨ul,reg⟩ := atU.done (by omega)
  rw [walkLength b.toCode pr] at ul
  exact ⟨ft.trans fu (by intro a n h;rw [allWrites,Janus.outside_append] at h;exact h),
    atU.input.1.1,u3.trans t3,(fu.readLE _ _ (b.places.whole _ _ lo).2.1).trans ptr0,
    ul,reg,atU.buf⟩

end SignHT
end HarnessX86.Process
