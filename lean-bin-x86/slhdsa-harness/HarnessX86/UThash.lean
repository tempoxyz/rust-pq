import HarnessX86.UCompute
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

theorem computer (h : Real w) : Compute w := by
  rcases h with rfl|rfl|rfl
  · exact compute16
  · exact compute24
  · exact compute32

theorem thash_values (h : Real w) (hp : Params p w.q) (e : Space w z s.mem)
    (pc : s.rip=BitVec.ofNat 64 w.q.thash) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+(w.frame-8)))
    (r : argRegs z s) (cache : Seed.Cached s.mem z.ctx w.q.n pk) (hr : ret<2^47)
    (ra : s.mem.readLE (z.sp+(w.frame-8)) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+w.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem (w.cover z) ∧
      outBytes t.mem z.dst w.q.n=Spec.T p pk (adrs s.mem z.addr) (get w z s.mem) := by
  have lo := e.lo
  have hi := e.hi
  have ct := e.ctx
  have ds := e.dst
  have sz := (layout h).sz
  refine chain (prepare h e pc h4 r) ?_
  rintro t tp ⟨rt,x,f,sl,md⟩
  have et := e.pass f (by simp [Format.writes];omega)
  refine chain (computer h s t z pk _ et tp rt x (cache.pass f (by simp [Format.writes];omega)) md) ?_
  rintro u up ⟨u4,k,g,b⟩
  have j : MemFrame s.mem u.mem (w.cover z) := f.trans g (by simp [Format.cover,Format.writes,effect];intros;omega)
  refine (close h s u z.sp ret up u4 hi hr k
    ((j.accessible _ _ _).trans (e.wr (by omega) (by omega))) (sl.frame g (by simp [effect];omega))
    (by rw [g.readLE _ _ (by simp [effect];omega),f.readLE _ _ (by simp [Format.writes];omega),ra])).mono ?_
  rintro y ⟨y4,cy,my⟩
  rw [my]
  exact ⟨y4,cy,j,b.trans (running_spec h hp.family hp.n cache.len (get_len _ _ _) _)⟩

/-- Caller rule for the hash over all WOTS+ endpoints. -/
theorem call (h : Real w) (hp : Params p w.q) (s t : State) (z : Args)
    (e : Room w.q z s.mem w.q.n 3880 0)
    (top : z.sk+4288≤2^47) (away : z.sp≤z.sk ∨ z.sk+4288≤z.sp-3880)
    (rd : s.mem.accessible z.sk 4288 false)
    (pc : t.rip=BitVec.ofNat 64 w.q.thash) (h4 : t.regs 4=BitVec.ofNat 64 (z.sp-8))
    (r : argRegs z t) (cache : Seed.Cached s.mem z.ctx w.q.n pk) (hr : ret<2^47)
    (mt : t.mem=s.mem.writeLE (z.sp-8) 8 ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(z.sp-3880,z.sp),(z.dst,z.dst+w.q.n)] ∧
      outBytes u.mem z.dst w.q.n=Spec.T p pk (adrs s.mem z.addr) (get w z s.mem) := by
  have lo := e.lo
  have hi := e.hi
  have al := e.align
  have hd := e.dst
  have hs := e.sk
  have hc := e.ctx
  have ha := e.addr
  have sizes : w.frame=1008 ∨ w.frame=2480 := by rcases h with rfl|rfl|rfl <;> decide
  have f : MemFrame s.mem t.mem [(z.sp-8,z.sp)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  let y := {z with sp:=z.sp-w.frame}
  have et := e.pass f (by simp;omega)
  have room : Space w y t.mem := by
    refine ⟨⟨?_,?_,?_,e.dstHi,e.skHi,e.ctxHi,e.addrHi,?_,?_,?_,?_,
      et.wd,et.skR,et.ctxR,et.addrR,et.wr ?_ ?_,et.rom⟩,top,?_,(f.accessible _ _ _).trans rd⟩ <;>
      simp only [y] <;> omega
  have sq : y.sp+(w.frame-8)=z.sp-8 := by simp [y];omega
  have retAddr : t.mem.readLE (y.sp+(w.frame-8)) 8=ret := by
    rw [sq,mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have byC : Seed.Cached t.mem y.ctx w.q.n pk := cache.pass f (by simp;omega)
  have ry : argRegs y t := by simp only [argRegs,y];exact r
  have exec := thash_values (s:=t) (z:=y) h hp room pc (h4.trans (congrArg (BitVec.ofNat 64) sq.symm))
    ry byC hr retAddr
  refine exec.mono ?_
  rintro u ⟨u4,gu,fu,b⟩
  rw [show y.sp+w.frame=z.sp by simp [y];omega] at u4
  have l := layout h
  refine ⟨u4,gu,f.trans fu (by simp [y,Format.cover];intros;omega),?_⟩
  simp only [y,get] at b ⊢
  rw [adrs_frame f _ (by simp;omega),vals_pass f (by simp;omega) l.width (by simpa using l.known.shape.cap)] at b
  exact b

end Sha.Thash
end HarnessX86.Process
