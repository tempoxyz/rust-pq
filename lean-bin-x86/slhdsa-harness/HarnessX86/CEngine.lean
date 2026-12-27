import HarnessX86.CBlocks
import HarnessX86.CFeed16
import HarnessX86.CFeed24
import HarnessX86.CFeed32
import HarnessX86.CCopy
import HarnessX86.CPad
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

structure Engine (r : C) : Prop where
  layout : Layout r
  clear : Clear r
  a : Body r.one
  aEnd : Latch r.one
  emit : Write r
  b : Body r.two
  bEnd : Latch r.two
  copyAB : Copy r r.second.done r.ab r.bb r.aa
  resume : Resume r
  c : Body r.three
  cEnd : Latch r.three
  copyBA : Copy r r.third.done r.ba r.aa r.bb
  clean : Clean r
  pad : Pad r

theorem engine16 : Engine c16 :=
  ⟨layout16,clear16,c16_1_body,c16_1_latch,addr16,c16_2_body,c16_2_latch,
    ab16,resume16,c16_3_body,c16_3_latch,ba16,clean16,pad16⟩
theorem engine24 : Engine c24 :=
  ⟨layout24,clear24,c24_1_body,c24_1_latch,addr24,c24_2_body,c24_2_latch,
    ab24,resume24,c24_3_body,c24_3_latch,ba24,clean24,pad24⟩
theorem engine32 : Engine c32 :=
  ⟨layout32,clear32,c32_1_body,c32_1_latch,addr32,c32_2_body,c32_2_latch,
    ab32,resume32,c32_3_body,c32_3_latch,ba32,clean32,pad32⟩

theorem Fields.pass (h : Fields r z m d) (l : Layout r) (f : MemFrame m m1 (work r z.sp)) :
    Fields r z m1 d := by
  obtain ⟨_,a,b,c,e⟩ := l.outside z.sp
  exact ⟨(f.readLE _ _ a).trans h.layer,(f.readLE _ _ b).trans h.tree,
    (f.readLE _ _ c).trans h.node,(f.readLE _ _ e).trans h.turns⟩

theorem expand (f : MemFrame m m1 (ab r sp)) : MemFrame m m1 (work r sp) :=
  f.mono (by simp [ab,work,scratch])
theorem spacePass (e : SignF.Space r.v sp m) (f : MemFrame m m1 (work r sp))
    (rt : m1.regions=m.regions) : SignF.Space r.v sp m1 := by
  have := e.lo
  have : 0x200000+0x27db0 ≤ bssEnd := by decide
  exact e.pass f rt (by simp [work,scratch,ab];omega)

theorem Core.pass (c : Core r z s i j) (l : Layout r) (k : Stream.Keep r.ix s t) :
    Core r z t i j := by
  have := l.ix
  exact ⟨(k _ (by decide) (by omega)).trans c.stack,(k _ l.ar.1 l.ar.2.1).trans c.ar,
    (k _ l.ir.1 l.ir.2.1).trans c.ir,(k _ l.jr.1 l.jr.2.2.2.2).trans c.jr⟩

theorem Core.inc (c : Core r z s i j) (l : Layout r) (k : Stream.Keep r.jr s t)
    (up : t.regs r.jr = BitVec.ofNat 64 (j+1)) : Core r z t i (j+1) :=
  ⟨(k _ (by decide) (Ne.symm l.jr.2.1)).trans c.stack,(k _ l.ar.1 l.ar.2.2).trans c.ar,
    (k _ l.ir.1 l.ir.2.2).trans c.ir,up⟩

theorem keep (l : Layout r) (k : Stream.Keep r.ix s t) : kept s t := by
  have := l.ix
  exact ⟨k _ (by decide) (by omega),k _ (by decide) (by omega)⟩

theorem Engine.seed (h : Engine r) (e : SignF.Space r.v z.sp s.mem) (c : Core r z s i j)
    (pc : s.rip = BitVec.ofNat 64 r.body) :
    ReachesRet image (BitVec.ofNat 64 r.first.done) s fun t =>
      Stream.Keep r.ix s t ∧ t.regs 0 = BitVec.ofNat 64 r.n ∧
      MemFrame s.mem t.mem [(z.sp+r.aa,z.sp+r.aa+208)] ∧
      sponge t.mem (z.sp+r.aa) =
        (outBytes s.mem (z.sp+r.v.pk) r.n).foldl Spec.Keccak.feed Spec.Keccak.initial ∧
      t.mem.readLE (z.sp+r.aa+200) 8 = r.n := by
  have l := h.layout
  have := l.width
  have := l.between
  have := l.above
  have := l.slots
  have := l.ix
  have := e.hi
  have := l.pk
  refine chain (h.clear s z.sp pc c.stack e.al (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨kt,t0,ti,mt⟩
  rw [zeroBlocks_ok] at mt
  have f : MemFrame s.mem t.mem [(z.sp+r.aa,z.sp+r.aa+208)] := by rw [mt];exact memFrame_writeLE' _ _ _ _
  have ct := c.pass l kt
  have init : sponge t.mem (z.sp+r.aa) = Spec.Keccak.initial := by rw [mt];exact init_sponge ..
  have pm : t.mem.readLE (z.sp+r.aa+200) 8 = 0 := congrArg Prod.snd init
  refine (shortLoop r.one h.a h.aEnd (by change r.ix ≠ 4;omega) (by change 3 ≤ 4;decide)
    (by change 4 ≠ r.ix;omega) l.width.2.1 t z.sp z.sp 0 tp ct.stack ct.stack ti t0
    (by change 0+r.n<136;omega) (by change z.sp+r.aa+208 ≤ _;omega)
    (by change z.sp+r.v.pk+r.n ≤ _;omega) (by dsimp only [C.one];omega)
    (by rw [f.accessible];exact e.wr (by omega) (by change z.sp+r.aa+208 ≤ _;omega))
    (by rw [f.accessible];exact e.rd (by omega) (by change z.sp+r.v.pk+r.n ≤ _;omega)) pm).mono ?_
  rintro u ⟨u0,_,ku,fu,pu,eu⟩
  simp only [Nat.zero_add] at u0 ku fu pu eu
  rw [init,bytes_frame f _ _ (by simp;omega)] at eu
  exact ⟨kt.trans (Stream.keepOfHeld ku),u0,f.trans fu (fun _ _ h => ⟨h,h⟩),eu,pu⟩

end SignChain
end HarnessX86.Process
