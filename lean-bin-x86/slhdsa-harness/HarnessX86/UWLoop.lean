import HarnessX86.UWSem
import HarnessX86.UWLast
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

abbrev Area (w : Format) (z : Args) (m : Memory) := Room w.q z m w.q.n 5064 4368
def temp (z : Args) := [(z.sp-5064,z.sp+4360)]
def work (z : Args) := [(z.sp-5064,z.sp+4328)]

theorem derive (h : Real w) (hp : Params p w.q) (e : Area w z s.mem)
    (pc : s.rip=BitVec.ofNat 64 w.q.wots) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+4360))
    (r : Keys.argRegs z s) (cache : Seed.Cached s.mem z.ctx w.q.n pk) :
    ReachesRet image (BitVec.ofNat 64 (w.q.wots+51)) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ savedArgs z s t ∧ MemFrame s.mem t.mem (temp z) ∧
      slots s t.mem (z.sp+4328) pushed ∧
      ∀j,j<w.q.l → outBytes t.mem (z.sp+40+64*j) 64=
        content p w.q (adrs s.mem z.addr) pk (outBytes s.mem z.sk w.q.n) j := by
  have lo := e.lo
  have hi := e.hi
  have ct := e.ctx
  have hs := e.sk
  have ha := e.addr
  have cap := (sites h).2.2.2.2
  refine chain ((sites h).1 s z pc h4 r (by omega) hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,rt,g,mt⟩
  let x := {s with mem:=reserved s z.sp}
  have fw : MemFrame (spill s (z.sp+4328) pushed) x.mem [(z.sp,z.sp+4328)] :=
    memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have f : MemFrame s.mem x.mem [(z.sp,z.sp+4360)] :=
    (spill_frame _ _ _).trans fw (by simp [pushed];intros;omega)
  have ex := e.pass f (by simp;omega)
  have room : Room w.q (secretArgs z) x.mem 4288 5064 0 := by
    refine ⟨lo,?_,e.align,?_,e.skHi,e.ctxHi,e.addrHi,?_,?_,?_,?_,
      ex.wr ?_ ?_,ex.skR,ex.ctxR,ex.addrR,ex.wr ?_ ?_,ex.rom⟩ <;> simp only [secretArgs] <;> omega
  refine (sk_call (layout h).known hp x t _ room tp t4 rt (cache.pass f (by simp;omega))
    (ret:=w.q.wots+51) (by omega) mt).mono ?_
  rintro u ⟨u4,c,fu,b⟩
  simp only [secretArgs] at fu b
  have j : MemFrame (spill s (z.sp+4328) pushed) u.mem (work z) :=
    fw.trans fu (by simp [work];intros;omega)
  refine ⟨u4,g.pass c,f.trans fu (by simp [temp];intros;omega),
    (spill_ok _ _ _).frame j (by simp [work]),?_⟩
  rw [adrs_frame f _ (by simp;omega),bytes_frame f _ _ (by simp;omega)] at b
  exact b

theorem advance (h : Real w) (hp : Params p w.q) (e : Area w z s.mem)
    (pc : s.rip=BitVec.ofNat 64 w.q.wots) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+4360))
    (r : Keys.argRegs z s) (cache : Seed.Cached s.mem z.ctx w.q.n pk) :
    ReachesRet image (BitVec.ofNat 64 (w.q.wots+93)) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ savedArgs z s t ∧ MemFrame s.mem t.mem (temp z) ∧
      slots s t.mem (z.sp+4328) pushed ∧
      Chained w z t.mem p (adrs s.mem z.addr) pk (outBytes s.mem z.sk w.q.n) := by
  have lo := e.lo
  have hi := e.hi
  have ct := e.ctx
  have cap := (sites h).2.2.2.2
  have l := (layout h).known.shape
  have len := l.cap
  refine chain (derive h hp e pc h4 r cache) ?_
  rintro t tp ⟨t4,g,f,sl,out⟩
  have et := e.pass f (by simp [temp];omega)
  refine chain ((sites h).2.1 t z.sp tp t4 (by omega) (by omega) (et.wr (by omega) (by omega))) ?_
  rintro u up ⟨u4,u7,u6,u2,u1,u8,u9,mu,c⟩
  rw [g.1,←BitVec.ofNat_add] at u7
  refine (runConst l t u z.sp (z.sp+40) z.ctx 0x200494 15 (w.q.wots+93) up u4 u7
    (u6.trans g.2.2.1) u2 u1 u8 u9 mu (by omega) (by omega) e.align (by omega)
    (by omega) (by omega) e.ctxHi (by omega) (et.wr (by omega) (by omega))
    (et.wr (by omega) (by omega)) et.ctxR et.rom (cache.pass f (by simp [temp];omega))
    (const15 et.rom.rom) (by decide) (by decide)).mono ?_
  rintro y ⟨y4,cy,fy,b⟩
  refine ⟨y4,(g.pass c).pass cy,f.trans fy (by simp [temp];intros;omega),sl.frame fy (by simp [pushed];omega),?_⟩
  intro j hj
  rw [b j hj,out j hj]

end Sha.Plus
end HarnessX86.Process
