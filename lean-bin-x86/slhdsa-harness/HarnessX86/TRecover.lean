import HarnessX86.TInputs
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

def accumulated (m : Memory) (off : Nat) := ∃ last, off ≤ last ∧ last ≤ off+3072 ∧ Pool m last

theorem Engine.reconstruct (c : Engine v) (pr : Verify.Profile v.s.v p) (live : Live z p)
    (e : Before v z s p out off ptr md pk sk) (pc : s.rip=BitVec.ofNat 64 v.sub)
    (r : pair v z s ptr p.xmssSigBytes) (index : s.regs 0=BitVec.ofNat 64 z.layer) :
    ReachesRet image (BitVec.ofNat 64 v.both) s fun t =>
      t.regs 3=s.regs 3 ∧ pair v z t ptr p.xmssSigBytes ∧
      MemFrame s.mem t.mem (recoveryArea v z.sp off) ∧ accumulated t.mem off ∧
      outBytes t.mem (z.sp+v.raw) v.n=node z p md sk pk := by
  have l := c.layout
  have h := e.data
  have lo := h.space.lo
  have hi := h.space.hi
  have lay := Nat.lt_of_lt_of_le live.hi pr.valid.d_le
  have ht := live.tree
  have shape := c.toCode
  have width := l.width.2.1
  have room : v.r.frame≤896 := c.dims.room.1
  have sb : (v.args z ptr p.hp).sp+v.r.frame=z.sp-32 := Nat.sub_add_cancel (by omega)
  refine bind (c.launch s z ptr p.xmssSigBytes p.hp pc r index (by omega) hi lay live.tree
    (h.space.wr (by omega) (by omega)) h.hp e.leaf) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,t1,t8,t9,kt,mt⟩
  obtain ⟨ft,ra,seed,tree,layer⟩ := stackArgs shape (by omega) hi lay ht mt
  have et := Before.pass shape e ft rt
  have valid := pr.recov c.dims
  have kp := live.small pr
  have := pr.valid.hp_le
  have start : Recovery.In v.r t (v.args z ptr p.hp) (z.sp+v.msg) := by
    refine ⟨by rw [sb,Nat.sub_sub];exact t4,t7,?_,?_,t1,by rw [← inSize shape pr] at t8;exact t8,
      t9,by rw [sb];exact seed,by rw [sb,show z.sp-32+8=z.sp-24 by omega];exact tree,
      by rw [sb,show z.sp-32+16=z.sp-16 by omega];exact layer⟩
    · rw [t6,BitVec.toNat_ofNat];change _=p.hp;omega
    · rw [t2,BitVec.toNat_ofNat];change _=z.kp;omega
  refine chain (c.recover.correct p valid rfl
    (inputs shape pr et.data live et.pool et.budget et.start et.last) tp start v.ret
    (by rw [sb,Nat.sub_sub];exact ra) l.ret.1) ?_
  rintro u up ⟨u4,ku,fu,spent,vu⟩
  rw [sb] at u4
  refine (c.resume u z.sp up u4 (by omega) (by omega)).mono ?_
  rintro a ⟨a4,ka,ma⟩
  have sv := (kt.trans ku).trans ka
  refine ⟨sv.r3,r.pass l sv a4,?_,by rw [ma];exact spent,?_⟩
  · rw [ma]
    dsimp only [H.args] at fu
    exact ft.trans fu (by simp [recoveryArea,pushedArgs,Recovery.callWrites,Recovery.inner,width];intros;omega)
  · rw [ma]
    change outBytes u.mem (z.sp+v.raw) v.r.n = Spec.xmssPkFromSig p z.kp
      (outBytes t.mem ptr (v.r.sigLen p.hp)) (outBytes t.mem (z.sp+v.msg) v.r.n)
      (outBytes t.mem (z.sp+v.s.pk) v.r.n) (v.args z ptr p.hp).address at vu
    rw [inSize shape pr,width,et.sig,et.msg,et.data.pk,same] at vu
    exact vu

theorem Engine.branch (c : Engine v) (pr : Verify.Profile v.s.v p) (live : Live z p)
    (e : Before v z s p out off ptr md pk sk) (pc : s.rip=BitVec.ofNat 64 v.w.stop)
    (r : SignChain.fixedStart v.c z s) (sizeReg : s.regs v.lr=BitVec.ofNat 64 p.xmssSigBytes)
    (pointer : s.regs v.pr=BitVec.ofNat 64 ptr) :
    ReachesRet image (BitVec.ofNat 64 v.both) s fun t =>
      t.regs 3=s.regs 3 ∧ pair v z t ptr p.xmssSigBytes ∧
      MemFrame s.mem t.mem (recoveryArea v z.sp off) ∧ accumulated t.mem off ∧
      outBytes t.mem (z.sp+v.raw) v.n=value z p md sk pk := by
  have h := e.data.space
  refine chain (c.test s z p.d ptr _ pc r sizeReg pointer live.hi pr.valid.d_le h.hi
    (h.wr (by omega) (by omega)) e.layer e.data.depth) ?_
  rintro t tp ⟨r1,idx,t3,mt⟩
  unfold value
  split at tp
  next last =>
    rw [ite_eq_left last]
    refine (c.skip t z.sp tp r1.1.1 h.al h.hi (by rw [mt];exact h.wr (by omega) (by omega))).mono ?_
    rintro u ⟨u4,sv,mu⟩
    rw [mt] at mu
    have f : MemFrame s.mem u.mem [(z.sp+v.raw,z.sp+v.raw+v.n)] := by rw [mu];exact copy_frame ..
    have := h.lo
    have := Append.consts
    exact ⟨sv.r3.trans t3,r1.pass c.layout sv u4,f.mono (by simp [recoveryArea] <;> intros <;> omega),
      ⟨off,by omega,by omega,e.pool.pass f (by simp;omega) (by simp;omega)⟩,by rw [mu,copy_out];exact e.msg⟩
  next more =>
    rw [ite_eq_right more]
    have et : Before v z t p out off ptr md pk sk :=
      Before.pass c.toCode e (by rw [mt];exact MemFrame.refl _ _) (by rw [mt])
    refine (c.reconstruct pr live et tp r1 idx).mono ?_
    rintro u ⟨u3,ru,fu,b⟩
    rw [mt] at fu
    exact ⟨u3.trans t3,ru,fu,b⟩

end SignHT
end HarnessX86.Process
