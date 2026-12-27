import HarnessX86.UWLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Plus
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys Thash
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

theorem wots_pk_gen (h : Real w) (hp : Params p w.q) (e : Area w z s.mem)
    (pc : s.rip=BitVec.ofNat 64 w.q.wots) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+4360))
    (r : Keys.argRegs z s) (cache : Seed.Cached s.mem z.ctx w.q.n pk)
    (hr : ret<2^47) (ra : s.mem.readLE (z.sp+4360) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+4368) ∧ saved s t ∧
      MemFrame s.mem t.mem (written z w.q.n 5064 4368) ∧
      outBytes t.mem z.dst w.q.n=Spec.wotsPkGen p (outBytes s.mem z.sk w.q.n) pk (adrs s.mem z.addr) := by
  have lo := e.lo
  have hi := e.hi
  have ct := e.ctx
  have ne := e.dst
  have ad := e.addr
  have l := (layout h).known.shape
  have wn := l.small
  refine chain (advance h hp e pc h4 r cache) ?_
  rintro t tp ⟨t4,g,f,sl,c⟩
  have et := e.pass f (by simp [temp];omega)
  refine chain ((sites h).2.2.1 s t z tp t4 g (by omega) (by omega) e.addrHi et.addrR
    (et.wr (by omega) (by omega))) ?_
  rintro u up ⟨u4,ru,u5,u13,mu⟩
  let x := {t with mem:=setPK t.mem z.sp z.addr}
  have fa : MemFrame t.mem x.mem [(z.sp+8,z.sp+36)] := (setPK_ok _ _ _).1
  have val : adrs x.mem (z.sp+8)=Spec.wotsPkAdrs (adrs s.mem z.addr) := by
    rw [←adrs_frame f _ (by simp [temp];omega)]
    exact (setPK_ok _ _ _).2
  have v := get_eq l hp cache.len (out_len s.mem z.sk w.q.n) (c.pass l.cap fa (by simp))
  have fx : MemFrame s.mem x.mem (temp z) := f.trans fa (by simp [temp];intros;omega)
  have ex := e.pass fx (by simp [temp];omega)
  have room : Room w.q (hashArgs z) x.mem w.q.n 3880 0 := by
    refine ⟨?_,?_,e.align,e.dstHi,?_,e.ctxHi,?_,?_,?_,?_,?_,ex.wd,
      accessible_read_of_write _ (ex.wr ?_ ?_),ex.ctxR,accessible_read_of_write _ (ex.wr ?_ ?_),
      ex.wr ?_ ?_,ex.rom⟩ <;> simp only [hashArgs] <;> omega
  refine chain (Thash.call h hp x u _ room (by simp [hashArgs] <;> omega) (Or.inl (by simp [hashArgs]))
    (accessible_read_of_write _ (ex.wr (by simp [hashArgs] <;> omega) (by simp [hashArgs] <;> omega)))
    up u4 ru (cache.pass fx (by simp [temp];omega)) (sites h).2.2.2.2 mu) ?_
  rintro a ap ⟨a4,ca,fg,out⟩
  rw [v] at out
  simp only [hashArgs] at fg out
  rw [val,assembled hp] at out
  have pack : MemFrame s.mem a.mem (written z w.q.n 5064 4368) :=
    fx.trans fg (by simp [temp,written];intros;omega)
  have slot := (sl.frame fa (by simp [pushed] <;> omega)).frame fg (by simp [pushed];omega)
  refine ((sites h).2.2.2.1 s a z.sp ret ap a4 hi hr (ca.r5.trans u5) (ca.r13.trans u13)
    ((pack.accessible _ _ _).trans (e.wr (by omega) (by omega))) slot
    (by rw [fg.readLE _ _ (by simp;omega),fx.readLE _ _ (by simp [temp]),ra])).mono ?_
  rintro b ⟨b4,sb,mb⟩
  rw [mb];exact ⟨b4,sb,pack,out⟩

/-- Call rule at a caller's aligned RSP, including the pushed return address. -/
theorem call (h : Real w) (hp : Params p w.q) (s t : State) (z : Args)
    (e : Room w.q z s.mem w.q.n 9432 0)
    (pc : t.rip=BitVec.ofNat 64 w.q.wots) (h4 : t.regs 4=BitVec.ofNat 64 (z.sp-8))
    (r : Keys.argRegs z t) (cache : Seed.Cached s.mem z.ctx w.q.n pk) (hr : ret<2^47)
    (mt : t.mem=s.mem.writeLE (z.sp-8) 8 ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(z.sp-9432,z.sp),(z.dst,z.dst+w.q.n)] ∧
      outBytes u.mem z.dst w.q.n=Spec.wotsPkGen p (outBytes s.mem z.sk w.q.n) pk (adrs s.mem z.addr) := by
  have lo := e.lo
  have hi := e.hi
  have al := e.align
  have hd := e.dst
  have hs := e.sk
  have hc := e.ctx
  have ha := e.addr
  have f : MemFrame s.mem t.mem [(z.sp-8,z.sp)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  let y := {z with sp:=z.sp-4368}
  have et := e.pass f (by simp;omega)
  have room : Area w y t.mem := by
    refine ⟨?_,?_,?_,e.dstHi,e.skHi,e.ctxHi,e.addrHi,?_,?_,?_,?_,
      et.wd,et.skR,et.ctxR,et.addrR,et.wr ?_ ?_,et.rom⟩ <;> simp only [y] <;> omega
  have sq : y.sp+4360=z.sp-8 := by simp [y];omega
  have retAddr : t.mem.readLE (y.sp+4360) 8=ret := by
    rw [sq,mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have byC : Seed.Cached t.mem y.ctx w.q.n pk := cache.pass f (by simp;omega)
  have ry : Keys.argRegs y t := by simp only [Keys.argRegs,y];exact r
  have exec := wots_pk_gen (s:=t) (z:=y) h hp room pc (h4.trans (congrArg (BitVec.ofNat 64) sq.symm))
    ry byC hr retAddr
  refine exec.mono ?_
  rintro u ⟨u4,gu,fu,all⟩
  rw [show y.sp+4368=z.sp by simp [y];omega] at u4
  refine ⟨u4,gu,f.trans fu (by simp [y,written];intros;omega),?_⟩
  have b := all
  simp only [y] at b
  rw [adrs_frame f _ (by simp;omega),bytes_frame f _ _ (by simp;omega)] at b
  exact b

end Sha.Plus
end HarnessX86.Process
