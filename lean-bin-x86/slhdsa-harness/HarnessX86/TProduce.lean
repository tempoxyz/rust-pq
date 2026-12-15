import HarnessX86.TRecover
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

theorem signedSize (c : Code v) (pr : Verify.Profile v.s.v p) :
    (signed z p md sk pk).length=p.xmssSigBytes := SignTree.lengthSig (c.params pr)

theorem Engine.produce (c : Engine v) (pr : Verify.Profile v.s.v p) (live : Live z p)
    (e : Meta v z.sp out p pk sk s.mem) (pool : Pool s.mem off) (budget : off+16000≤limit)
    (pc : s.rip=BitVec.ofNat 64 v.c.beginLayer) (inp : SignChain.In v.c z s len)
    (hi : len<2^47) (msg : outBytes s.mem (z.sp+v.msg) v.n=md) :
    ReachesRet image (BitVec.ofNat 64 v.w.stop) s fun t =>
      t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (SignTree.changes v.w z.sp off) ∧
      (v.n=32 → t.mem.readLE (z.sp+v.c.amount) 8=len) ∧ SignChain.fixedStart v.c z t ∧
      t.regs v.lr=BitVec.ofNat 64 p.xmssSigBytes ∧ ∃ src last,
        off≤last ∧ last≤off+12800 ∧ Arena.base+off≤src ∧
        t.regs v.pr=BitVec.ofNat 64 src ∧ Before v z t p out last src md pk sk := by
  have shape := c.toCode
  have w := c.layout.width.1
  have lay : z.layer<2^32 := Nat.lt_of_lt_of_le live.hi (Nat.le_trans pr.valid.d_le (by decide))
  refine bind (c.signer.correct (md:=md) (pk:=pk) (sk:=sk) (c.params pr) e.space pool pc inp hi
    (by rw [w];exact msg) live.tree lay live.kp (by rw [w];exact e.pk) (by rw [w];exact e.sk)
    ⟨pr.valid.hp_pos,pr.valid.hp_le⟩ e.hp (by omega)) ?_
  rintro t tp rt ⟨t3,ft,⟨rg,ly,kp,cache,src,last,pool',a,b,bot,top,pt,val⟩⟩
  obtain ⟨_,_,_,_,keep,_⟩ := c.layout.sep z.sp off e.space.lo
  have sz : (SignTree.sig z p md sk pk).length=p.xmssSigBytes := signedSize shape pr
  rw [sz] at top rg val
  exact ReachesRet.done tp ⟨t3,ft,fun n => cache (w.trans n),rg.1,rg.2.2,src,last,a,b,bot,pt,
    ⟨e.pass c.places (treePart ft) rt,pool',by omega,by omega,top,val,
      (bytes_frame ft _ _ keep).trans msg,kp,ly⟩⟩

theorem Engine.restoreMsg (c : Engine v) (pr : Verify.Profile v.s.v p) (live : Live z p)
    (e : Before v z s p out off ptr md pk sk) (pc : s.rip=BitVec.ofNat 64 v.w.stop)
    (r : SignChain.fixedStart v.c z s) (sizeReg : s.regs v.lr=BitVec.ofNat 64 p.xmssSigBytes)
    (pointer : s.regs v.pr=BitVec.ofNat 64 ptr)
    (cut : v.n=32 → s.mem.readLE (z.sp+v.c.amount) 8=len) :
    ReachesRet image (BitVec.ofNat 64 v.test) s fun t =>
      t.regs 3=s.regs 3 ∧ prior v z t ptr p.xmssSigBytes len ∧
      MemFrame s.mem t.mem (recoveryArea v z.sp off) ∧ accumulated t.mem off ∧
      outBytes t.mem (z.sp+v.msg) v.n=value z p md sk pk ∧
      outBytes t.mem ptr p.xmssSigBytes=signed z p md sk pk := by
  have l := c.layout
  have h := e.data.space
  have lo := h.lo
  have := Append.consts
  have := e.last
  have := e.pool.free
  refine chain (c.branch pr live e pc r sizeReg pointer) ?_
  rintro t tp ⟨t3,r1,ft,⟨last,ol,oh,po⟩,vt⟩
  refine (c.restore t z.sp len tp r1.1.1 h.al h.hi
    (by rw [ft.accessible];exact h.wr (by omega) (by omega))
    (fun eq => (ft.readLE _ _ (c.places.recovery _ _ lo).2.2).trans (cut eq))).mono ?_
  rintro u ⟨u4,sv,cur,mu⟩
  have fu : MemFrame t.mem u.mem [(z.sp+v.msg,z.sp+v.msg+v.n)] := by rw [mu];exact copy_frame ..
  have f := ft.trans fu (rs'' := recoveryArea v z.sp off)
    (by simp [recoveryArea] <;> intros <;> omega)
  have pu := po.pass fu (by simp;omega) (by simp;omega)
  exact ⟨sv.r3.trans t3,⟨r1.pass l sv u4,cur⟩,f,⟨last,ol,oh,pu⟩,by rw [mu,copy_out];exact vt,
    (bytes_frame f _ _ (by simp [recoveryArea];omega)).trans e.sig⟩

end SignHT
end HarnessX86.Process
