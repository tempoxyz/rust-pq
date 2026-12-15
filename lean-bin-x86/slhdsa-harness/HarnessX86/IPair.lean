import HarnessX86.ICore
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}
variable {z : Args}

/-- The portable two-input SHA2-128 hash, including the 128-byte red zone. -/
theorem correct (hf : p.family=.sha2) (hn : p.n=16)
    (e : Room z s.mem) (pc : s.rip=0x20b0e0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+352)) (r : Registers z s)
    (cache : Seed.Cached s.mem z.ctx 16 pk) (hr : ret<2^47)
    (ra : s.mem.readLE (z.sp+352) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+360) ∧ saved s t ∧
      MemFrame s.mem t.mem [(z.sp,z.sp+352),(z.d,z.d+16)] ∧
      outBytes t.mem z.d 16=Spec.H p pk (adrs s.mem z.addr) (outBytes s.mem z.l 16++outBytes s.mem z.r 16) := by
  have nd := e.nd
  refine chain (calculated e pc h4 r (v:=Seed.short pk 16) cache.first (Seed.short_len _ _)) ?_
  rintro t tp ⟨t4,f,sl,out⟩
  refine (leave s t z.sp ret tp t4 e.hi ((f.accessible _ _ _).trans e.stack) sl hr
    ((f.readLE _ _ (by simp;omega)).trans ra)).mono ?_
  rintro u ⟨u4,g,mu⟩
  rw [mu,spec hf hn cache.len (out_len _ _ _) (out_len _ _ _)]
  exact ⟨u4,g,f,out⟩

theorem call (hf : p.family=.sha2) (hn : p.n=16) (s t : State) (z : Args)
    (e : Room z s.mem) (pc : t.rip=0x20b0e0#64)
    (h4 : t.regs 4=BitVec.ofNat 64 (z.sp+352)) (r : Registers z t)
    (cache : Seed.Cached s.mem z.ctx 16 pk) (hr : ret<2^47)
    (mt : t.mem=s.mem.writeLE (z.sp+352) 8 ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (z.sp+360) ∧ saved t u ∧
      MemFrame s.mem u.mem [(z.sp,z.sp+360),(z.d,z.d+16)] ∧
      outBytes u.mem z.d 16=Spec.H p pk (adrs s.mem z.addr) (outBytes s.mem z.l 16++outBytes s.mem z.r 16) := by
  have f : MemFrame s.mem t.mem [(z.sp+352,z.sp+360)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp <;> intros <;> omega)
  have et : Room z t.mem := by
    have lo := e.lo
    exact ⟨e.lo,e.hi,e.hd,e.hc,e.ha,e.hl,e.hr,e.nd,e.nc,e.na,e.nl,e.nr,
      (f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.out,
      (f.accessible _ _ _).trans e.ctx,(f.accessible _ _ _).trans e.addr,
      (f.accessible _ _ _).trans e.left,(f.accessible _ _ _).trans e.right,
      e.rom.pass f (by simp;omega)⟩
  have nc := e.nc
  have na := e.na
  have nl := e.nl
  have nr := e.nr
  refine (correct hf hn et pc h4 r (cache.pass f (by simp;omega)) hr
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)])).mono ?_
  rintro u ⟨u4,g,fu,b⟩
  rw [adrs_frame f _ (by simp;omega),bytes_frame f _ _ (by simp;omega),bytes_frame f _ _ (by simp;omega)] at b
  exact ⟨u4,g,f.trans fu (by simp;intros;omega),b⟩

end Sha.SmallPair
end HarnessX86.Process
