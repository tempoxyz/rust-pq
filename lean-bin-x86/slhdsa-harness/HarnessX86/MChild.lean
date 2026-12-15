import HarnessX86.MVector
import HarnessX86.MCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree
open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

structure Code (w : M) : Prop where
  layout : Layout w
  wots : SignChain.Signer w.c
  start : Begin w
  launch : Launch w
  resume : Resume w
  turn : Turn w
  tree : X.Code w.x
  clone : X.Layout w.x
  append : Append.Code w.q

theorem code16 : Code m16 :=
  ⟨layout16,SignChain.signer16,begin16,launch16,resume16,turn16,X.code16,X.layout16,Append.codeXmss16⟩
theorem code24 : Code m24 :=
  ⟨layout24,SignChain.signer24,begin24,launch24,resume24,turn24,X.code24,X.layout24,Append.codeXmss24⟩
theorem code32 : Code m32 :=
  ⟨layout32,SignChain.signer32,begin32,launch32,resume32,turn32,X.code32,X.layout32,Append.codeXmss32⟩

theorem Code.matching (c : Code w) (pr : SignChain.Params w.c p) : X.Match w.x p := by
  have eq := c.layout.width.1
  refine ⟨pr.fam,pr.width.trans eq.symm,by rw [Spec.Params.w,pr.lg],?_⟩
  change p.len=2*w.x.n+3
  rw [eq,← pr.size]

theorem Code.child (c : Code w) (pr : SignChain.Params w.c p)
    (e : Env w z s.mem p.hp pk sk) (pc : s.rip=BitVec.ofNat 64 w.head)
    (r : Regs w z s j len) (hj : j<p.hp) :
    ReachesRet image (BitVec.ofNat 64 w.q.pc) s fun t =>
      Regs w z t j len ∧ t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (childArea w z.sp) ∧
      outBytes t.mem (z.sp+w.q.src) w.n=point z p pk sk j := by
  have g := c.layout
  have lo := e.space.lo
  have hi := e.space.hi
  have b := e.height
  have h := e.fits hj
  have sm := Nat.lt_of_lt_of_le e.kp (Nat.pow_le_pow_right (by decide : 0<2) (by omega : p.hp≤32))
  have := c.clone.max
  have fr : w.x.frame=112+2*w.x.n := rfl
  have sub : (node w z).sp+w.x.frame=z.sp-16 := Nat.sub_add_cancel (by omega)
  refine bind (c.launch s z j pc r.1 r.2.1 sm (by omega) (by omega) hi
    (e.space.wr (by omega) (by omega)) e.book.layer e.book.leaf) ?_
  rintro t tp rt ⟨t4,kt,tr,mt⟩
  have ft : MemFrame s.mem t.mem (childArea w z.sp) := by
    rw [mt,invoke]
    repeat apply memFrame_write_in _ _ _ _ (by simp [childArea];intros;omega)
    exact MemFrame.refl _ _
  have et := e.pass g (small (origin:=0) ft) rt
  have ly : t.mem.readLE (z.sp-16) 8=z.layer := by
    rw [mt,invoke,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self];have := e.layer;omega
  have call : X.Call w.x (node w z) t (SignF.sib z.kp j) j :=
    ⟨et.ready g c.wots.body.layout c.wots.body.chain.layout c.clone hj,tr,tp,
      by rw [sub,Nat.sub_sub];exact t4,by rw [sub,Verify.lowWord ly e.layer];rfl,h,by omega⟩
  refine chain (c.tree.correct (c.matching pr) j t (node w z) _ call w.ret
    (by rw [sub,Nat.sub_sub,mt,invoke,readLE_writeLE_self];have := g.ret;omega) g.ret) ?_
  rintro u up ⟨u4,ku,fu,vu⟩
  rw [sub] at u4
  refine (c.resume u z.sp up u4 (by omega) (by omega)).mono ?_
  rintro a ⟨a4,ka,ma⟩
  have sv := (kt.trans ku).trans ka
  have n := g.width.1
  refine ⟨r.pass g sv a4,sv.r3,?_,?_⟩
  · rw [ma]
    exact ft.trans fu (by simp [childArea,X.writes,node,X.room];intros;omega)
  · rw [ma]
    dsimp only [X.fromChildren,node,X.Args.addr] at vu
    rw [n,et.book.sk,et.book.pk] at vu
    exact vu

end SignTree
end HarnessX86.Process
