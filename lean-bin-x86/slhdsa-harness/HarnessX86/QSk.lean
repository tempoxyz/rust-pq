import HarnessX86.QSecret
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

/-- The three sk_blocks implementations: derive every secret in a SHA-256
    batch, retag just the address-type bytes and return the copied blocks. -/
theorem sk_blocks (h : Known q) (hp : Params p q) (e : SkRoom q z s.mem)
    (pc : s.rip=BitVec.ofNat 64 q.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+4328))
    (r : argRegs z s) (cache : Seed.Cached s.mem z.ctx q.n pk) (hr : ret<2^47)
    (ra : s.mem.readLE (z.sp+4328) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+4336) ∧ saved s t ∧
      MemFrame s.mem t.mem (written z 4288 728 4336) ∧
      ∀j,j<q.l → outBytes t.mem (z.dst+64*j) 64=
        content p q (adrs s.mem z.addr) pk (outBytes s.mem z.sk q.n) j := by
  have lo := e.lo
  have hi := e.hi
  have ne := e.dst
  have hl := h.shape.cap
  refine chain (withType h hp e pc h4 r cache) ?_
  rintro t tp ⟨t4,g,f,sl,all⟩
  have et := e.pass f (by simp [batchFrame];omega)
  have hw := et.wr (a:=z.sp-8) (k:=8) (by omega) (by omega)
  refine chain ((handlers h).2.2.2.1 t z.sp tp t4 (by omega) (by omega) hw et.rom.copy) ?_
  rintro u up ⟨u4,u7,u6,u2,mu,su⟩
  have src := accessible_read_of_write _ (et.wr (a:=z.sp+16) (k:=4288) (by omega) (by omega))
  refine chain (Sha.move t u z.sp z.dst (z.sp+16) 4288 q.back up u4 (u7.trans g.1)
    (u6.trans g.2.2.1) u2 mu (by omega) (by omega) h.shape.back e.dstHi (by omega)
    (by omega) (by omega) (by omega) et.wd src hw) ?_
  rintro w wp ⟨w4,_,cw,fw,bs⟩
  have common : Common s w := ((g.keep su).keep cw).2.2.2
  have joined : MemFrame s.mem w.mem (written z 4288 728 4336) :=
    f.trans fw (by simp [written,batchFrame];intros;omega)
  have exit := (handlers h).2.2.2.2 s w z.sp ret wp w4 hi hr common
    ((joined.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    (sl.frame fw (by simp [pushSet];omega))
    (by rw [fw.readLE _ _ (by simp;omega),f.readLE _ _ (by simp [batchFrame]),ra])
  refine exit.mono ?_
  rintro y ⟨y4,sy,my⟩
  rw [my]
  refine ⟨y4,sy,joined,?_⟩
  intro j hj
  exact (part bs (64*j) 64 (by omega)).trans (all j hj)

/-- Call rule at a caller's aligned RSP, including the pushed return address. -/
theorem sk_call (h : Known q) (hp : Params p q) (s t : State) (z : Args)
    (e : Room q z s.mem 4288 5064 0)
    (pc : t.rip=BitVec.ofNat 64 q.entry) (h4 : t.regs 4=BitVec.ofNat 64 (z.sp-8))
    (r : argRegs z t) (cache : Seed.Cached s.mem z.ctx q.n pk) (hr : ret<2^47)
    (mt : t.mem=s.mem.writeLE (z.sp-8) 8 ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(z.sp-5064,z.sp),(z.dst,z.dst+4288)] ∧
      ∀j,j<q.l → outBytes u.mem (z.dst+64*j) 64=
        content p q (adrs s.mem z.addr) pk (outBytes s.mem z.sk q.n) j := by
  have lo := e.lo
  have hi := e.hi
  have al := e.align
  have hd := e.dst
  have hs := e.sk
  have hc := e.ctx
  have ha := e.addr
  have f : MemFrame s.mem t.mem [(z.sp-8,z.sp)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  let y := {z with sp:=z.sp-4336}
  have et := e.pass f (by simp;omega)
  have room : SkRoom q y t.mem := by
    refine ⟨?_,?_,?_,e.dstHi,e.skHi,e.ctxHi,e.addrHi,?_,?_,?_,?_,
      et.wd,et.skR,et.ctxR,et.addrR,et.wr ?_ ?_,et.rom⟩ <;> simp only [y] <;> omega
  have sq : y.sp+4328=z.sp-8 := by simp [y];omega
  have retAddr : t.mem.readLE (y.sp+4328) 8=ret := by
    rw [sq,mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have byC : Seed.Cached t.mem y.ctx q.n pk := cache.pass f (by simp;omega)
  have ry : argRegs y t := by simp only [argRegs,y];exact r
  have exec := sk_blocks (s:=t) (z:=y) h hp room pc (h4.trans (congrArg (BitVec.ofNat 64) sq.symm))
    ry byC hr retAddr
  refine exec.mono ?_
  rintro u ⟨u4,gu,fu,all⟩
  rw [show y.sp+4336=z.sp by simp [y];omega] at u4
  refine ⟨u4,gu,f.trans fu (by simp [y,written];intros;omega),?_⟩
  intro j hj
  have b := all j hj
  simp only [y] at b
  rw [adrs_frame f _ (by simp;omega),bytes_frame f _ _ (by simp;omega)] at b
  exact b

end Sha.Keys
end HarnessX86.Process
