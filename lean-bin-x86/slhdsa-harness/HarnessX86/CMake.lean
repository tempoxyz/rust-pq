import HarnessX86.CDigits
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
variable {ds : List Nat}

/-- One loop entry: run the linked digit routine, returning a disjoint
vector of little-endian words before allocating the output bytes. -/
structure Params (r : C) (p : Spec.Params) : Prop where
  fam : p.family=.shake
  width : p.n=r.n
  lg : p.lgw=4
  l1 : p.len1=2*p.n
  l2 : p.len2=3

theorem Params.size (pr : Params r p) : r.wlen=p.len := by
  rw [Spec.Params.len,pr.l1,pr.l2,pr.width]

def beginAreas (r : C) (sp origin : Nat) :=
  [(sp-248,sp),(sp+r.amount,sp+r.amount+8),(sp+r.delta,sp+r.delta+24),(Arena.base+origin,cursor+8)]

structure StartAt (r : C) (z : Args) (s : State) (origin dp cap off len : Nat) (ds : List Nat) : Prop where
  header : Header r z s
  stored : r.n=32 → s.mem.readLE (z.sp+r.amount) 8=len
  pool : Pool s.mem off
  words : Words s.mem (z.sp+r.delta) dp cap off ds
  past : origin ≤ off
  high : off ≤ origin+3072

theorem Digit.make (c : Digit r) (l : LayoutW r) (amount : r.n=32 → r.amount+8≤r.delta) (pr : Params r p)
    (e : SignF.Space r.v z.sp s.mem) (pool : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 r.beginLayer) (inp : In r z s len) (hi : len<2^47)
    (msg : outBytes s.mem (z.sp+r.msg) r.n=md) (budget : origin+3072≤limit) :
    ReachesRet image (BitVec.ofNat 64 r.header) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (beginAreas r z.sp origin) ∧
      ∃ dp cap off, StartAt r z t origin dp cap off len (Spec.wotsDigits p md) := by
  have a := e.lo
  have b := e.hi
  have := e.al
  have := c.extent
  have := Append.consts
  have := l.top
  have := c.gap
  have size : md.length=r.n := by rw [← msg,out_len]
  refine chain (c.call s z len pc inp hi (by omega) e.hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨k,t4,t7,t6,ta,tl,tk,mt⟩
  have f : MemFrame s.mem t.mem [(z.sp-8,z.sp),(z.sp+r.amount,z.sp+r.amount+8)] := by
    rw [mt,spillLen]
    apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    split
    · apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega);exact MemFrame.refl _ _
    · exact MemFrame.refl _ _
  have mem := pool.pass f (by simp;omega) (by simp;omega)
  have space : Digits.Space t.mem (z.sp-128) origin := by
    refine ⟨by omega,by omega,by omega,?_,mem⟩
    rw [f.accessible];exact e.wr (by omega) (by omega)
  have src : Digits.Source t.mem (z.sp-128) origin (z.sp+r.msg) r.digits.n md := by
    rw [c.width];refine ⟨by omega,.inr (.inr (by omega)),?_,(bytes_frame f _ _ (by simp;omega)).trans msg,size⟩
    rw [f.accessible];exact e.rd (by omega) (by omega)
  have sb : z.sp-128+120=z.sp-8 := by omega
  refine (c.build.correct p (pr.width.trans c.width.symm) pr.lg pr.l1 pr.l2 t (z.sp-128)
    (z.sp+r.delta) (z.sp+r.msg) origin r.header md space src tp (by rw [sb,t4]) t7 t6 (by omega) (by omega)
    (by rw [f.accessible];exact e.wr (by omega) (by omega)) budget c.extent.2.2
    (by rw [sb,mt,readLE_writeLE_self];omega)).mono ?_
  rintro u ⟨sv,u4,⟨a0,b0,o,ol,oh,_,po,words⟩,fu⟩
  have frame := f.trans fu (rs'' := beginAreas r z.sp origin) (by simp [beginAreas,Digits.writes];intros;omega)
  obtain ⟨la,kp⟩ := c.live t u sv
  have kept1 : kept s u := k.trans ⟨sv.r3,sv.r15⟩
  refine ⟨kept1,frame,a0,b0,o,⟨⟨⟨by rw [u4,Nat.sub_add_cancel (by omega)],(l.hold t u sv).1.trans
    (ta.trans inp.1.2.1),kept1.2.trans inp.1.2.2⟩,la.trans tl,fun ne=>kp.trans (tk ne),?_⟩,?_,po,words,ol,oh⟩⟩
  · intro h32
    have h := (c.core z.sp).2.2
    simp at h
    exact (frame.readLE _ _ (by simp [beginAreas];omega)).trans (inp.2.2.2.2.2.1 h32)
  · intro h32
    have ne := amount h32
    rw [fu.readLE _ _ (by simp [Digits.writes];omega),mt,spillLen,ite_eq_left h32,
      readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self];omega

end SignChain
end HarnessX86.Process
