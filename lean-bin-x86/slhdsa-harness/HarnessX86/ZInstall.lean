import HarnessX86.ZExecute
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

variable {caller : State} {r : Bytes}

/-- The exact input required by the remainder of Algorithm 19. -/
structure Installed (v : Z) (p : Spec.Params) (s : State) (q : SignF.Input) (origin : Nat)
    (r : Bytes) : Prop where
  env : SignHT.BeforeHT v.h q.sp q.out p q.pk q.sk s.mem
  parameters : Verify.Params s.mem q.par p
  digest : SignF.Digest q p s.mem origin
  fields : SignF.Locals v.s q p s.mem
  digits : BaseB.Spill v.s.b (q.bits p) s.mem
  atHead : BaseB.Initial v.s.b (q.bits p) s
  legal : q.kp<2^p.hp
  savedR : outBytes s.mem (q.sp+v.s.r) v.h.n=r

def staged (v : Z) (sp : Nat) := parseA v sp ++ later v sp

theorem stages (b : Parser v p) (c : Execute v) (sp a n : Nat)
    (h : a+n≤sp ∨ sp+v.s.save≤a) : Outside a n (staged v sp) := by
  rw [staged,Janus.outside_append]
  exact ⟨b.gap.stack sp a n h,c.safe.top sp a n h⟩

theorem install (l : Layout v) (b : Parser v p) (c : Execute v)
    (e : Ready v p caller s sp par out ra ptr r dg sk pk)
    (pc : s.rip=BitVec.ofNat 64 v.hm)
    (bot : Arena.base≤ptr) (top : ptr+p.m≤Arena.base+origin) (pool : Pool s.mem origin) :
    ReachesRet image (BitVec.ofNat 64 v.s.b.head) s fun t =>
      MemFrame s.mem t.mem (SignHT.used v.h sp origin) ∧ SignHT.Trailer v.h sp out ra caller t.mem ∧
      Pool t.mem origin ∧ Installed v p t (SignHT.payload sp par out ptr p dg sk pk) origin r := by
  have pr := b.profile
  have lo := e.space.lo
  have := e.record.top
  have := e.trailer.hi
  have := pr.valid.m_eq
  have := l.input
  have := pool.free
  have := Append.consts
  have pb : v.pub+v.n≤bssEnd := by unfold Z.pub;omega
  have aa : 0x200000+0x27db0≤bssEnd := by decide
  obtain ⟨ht,hl⟩ := Verify.small_fields pr dg
  refine bind (b.read e pc (by omega) (pool.rd bot (by omega))) ?_
  rintro t tp rt ⟨ft,cut⟩
  have et := e.space.pass ft rt (b.gap.stack _ _ _ (.inl (by omega)))
  obtain ⟨sk1,r1,p1,o1⟩ := b.gap.key sp
  have old := fun h => (ft.readLE _ _ o1).trans (e.dst.2 h)
  refine bind (c.run et pr.valid tp cut old ((ft.accessible _ _ _).trans e.input)
    pb (by omega) ht hl) ?_
  rintro u up ru ⟨fu,regs⟩
  rw [bytes_frame ft _ _ (b.gap.stack _ _ _ (.inl (by omega))),e.publicSeed] at regs
  have f := ft.trans fu (rs'':=staged v sp) (by intro a n h;rw [staged,Janus.outside_append] at h;exact h)
  have f0 := f.mono (rs':=SignHT.used v.h sp origin) (by
    intro a n h
    refine stages b c sp a n ?_
    rcases h.1 with z|z
    · exact .inl (Nat.le_trans z (Nat.sub_le _ _))
    · exact .inr z)
  have space' := e.space.pass f (ru.trans rt) (stages b c _ _ _ (.inl (by omega)))
  obtain ⟨ko,md,hp,ln,sm,p2,sk2,r2⟩ := c.safe.keep sp
  have hs := (fu.readLE _ _ hp).trans cut.plan.high
  have hx := (fu.readLE _ _ md).trans cut.plan.src
  have hk := (fu.readLE _ _ ko).trans cut.plan.treeCount
  have hz := (fu.readLE _ _ ln).trans cut.plan.len
  have qpar := (fu.readLE _ _ p2).trans ((ft.readLE _ _ p1).trans e.params)
  have k0 := (bytes_frame fu _ _ sk2).trans ((bytes_frame ft _ _ sk1).trans e.secret)
  have rv := (bytes_frame fu _ _ r2).trans ((bytes_frame ft _ _ r1).trans e.nonce)
  have q := e.record.frame f (stages b c _ _ _ (.inl (by omega)))
  have val : outBytes u.mem ptr p.mdBytes=dg.take p.mdBytes := by
    rw [bytes_frame f _ _ (stages b c _ _ _ (.inl (by omega))),out_take _ _ _ p.m (by omega),e.data]
  have pp := pool.pass f (stages b c _ _ _ (.inl (by omega))) (stages b c _ _ _ (.inl (by omega)))
  let z := SignHT.payload sp par out ptr p dg sk pk
  obtain ⟨oa,nw,mi,ni,ki⟩ := c.index
  have spill : BaseB.Spill v.s.b (z.bits p) u.mem := by
    refine ⟨?_,fun _ => regs.slots.mask,fun _ => ?_,?_,?_⟩
    · rw [oa,nw];exact regs.slots.level
    · rw [mi];exact hx
    · rw [ni];exact hz
    · rw [ki];exact hk
  have widthEq := l.sizes.1
  have equal := l.sizes.2.1
  refine ReachesRet.done up ⟨f0,e.trailer.pass f0,pp,?_,q,⟨bot,?_,ht,hl,val⟩,?_,spill,
    ⟨up,regs.head,regs.slots.cap,regs.slots.first,regs.slots.size⟩,?_,?_⟩
  · refine ⟨space',hs,(fu.readLE (sp+v.s.shift) 8 (sm.of_sub (by omega) (by omega))).trans cut.shift,?_,
      regs.slots.dest,?_,?_⟩
    · have gap : v.h.mask=v.s.shift+8 := rfl
      exact (fu.readLE (sp+v.h.mask) 8 (sm.of_sub (by omega) (by omega))).trans cut.mask
    · rw [← equal];exact regs.pub
    · rw [← equal];exact k0
  · change ptr+p.mdBytes≤Arena.base+origin;omega
  · refine ⟨⟨?_,?_,regs.tree,regs.typ,regs.key,hk,regs.slots.level,regs.slots.four,hx⟩,
      qpar,regs.slots.dest,regs.slots.leaf,hz,regs.point.point _ rfl rfl rfl rfl⟩
    · rw [← widthEq];exact k0
    · rw [← widthEq];exact regs.pub
  · change Spec.digestLeaf p dg < 2^p.hp
    rw [Spec.digestLeaf,pr.hg];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [← equal];exact rv

end PrfMsg
end HarnessX86.Process
