import HarnessX86.JLink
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
open Serialize (J)
variable {j0 : J} {q : SignF.Input} {caller : State} {ra : Nat}

/-- From base_2b on the message digest through the return to the
external signing wrapper. This is execution of Algorithm 19 after H_msg,
including the reconstruction on the just produced FORS signature. -/
theorem Body.correct (b : Body v) (pr : Verify.Profile v.s.v p)
    (tr : Trailer v q.sp q.out ra caller s.mem) (e : BeforeHT v q.sp q.out p q.pk q.sk s.mem)
    (par : Verify.Params s.mem q.par p) (dg : SignF.Digest q p s.mem origin)
    (h : SignF.Locals v.s q p s.mem) (pool : Pool s.mem origin) (budget : origin+970000≤limit)
    (spill : BaseB.Spill v.s.b (q.bits p) s.mem) (start : BaseB.Initial v.s.b (q.bits p) s)
    (kp : q.kp<2^p.hp) (r : outBytes s.mem (q.sp+v.s.r) v.n=xs) :
    ReachesRet image (BitVec.ofNat 64 ra) s fun t =>
      t.regs 4=BitVec.ofNat 64 (q.sp+v.s.frame) ∧ saved caller t ∧
      MemFrame s.mem t.mem (writesTo v q.sp q.out origin) ∧ Output t.mem q.out (assembled q p xs) := by
  have lo := tr.lo
  have := par.top
  have : 0x200000+0x27db0≤Arena.base ∧ 0x200000+0x27db0≤bssEnd := by decide
  refine bind (b.forest.correct pr e.space dg h pool (by omega) spill start) ?_
  rintro t tp rt ⟨ft,ptr,o,res,bot,top⟩
  obtain ⟨a,g,c,d,w,l,u,k⟩ := b.safe q.sp origin lo
  have f := ft.mono (rs':=used v q.sp origin) k
  have et : BeforeHT v q.sp q.out p q.pk q.sk t.mem :=
    ⟨e.space.pass f rt (by simp [used];omega),(ft.readLE _ _ a).trans e.hp,
      (ft.readLE _ _ g).trans e.shift,(ft.readLE _ _ c).trans e.mask,
      (ft.readLE _ _ d).trans e.output,(bytes_frame ft _ _ w).trans e.pk,(bytes_frame ft _ _ l).trans e.sk⟩
  refine (b.later pr (tr.pass f) et (par.frame f (by simp [used];omega))
    tp res dg.tree kp (by omega) ((bytes_frame ft _ _ u).trans r)).mono ?_
  rintro x ⟨x4,sv,fx,out⟩
  exact ⟨x4,sv,f.trans fx (by simp [writesTo,used];intros;omega),out⟩

/-- Composition point for both the digest parser and the randomizer. -/
def payload (sp par out ptr : Nat) (p : Spec.Params) (dg sk pk : Bytes) : SignF.Input :=
  ⟨sp,Spec.digestTree p dg,Spec.digestLeaf p dg,ptr,sk,pk,dg.take p.mdBytes,par,out⟩

theorem internal (sp par out ptr : Nat) (p : Spec.Params) (msg sk rand : Bytes) :
    let r := Spec.PRFmsg p (Spec.block p sk 1) rand msg
    let d := Spec.Hmsg p r (Spec.block p sk 2) (Spec.block p sk 3) msg
    assembled (payload sp par out ptr p d (Spec.block p sk 0) (Spec.block p sk 2)) p r =
      Spec.slhSignInternal p msg sk rand := by rfl

end SignHT
end HarnessX86.Process
