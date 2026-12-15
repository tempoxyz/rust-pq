import HarnessX86.LPrepared
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

/-- Algorithm 8 starts each chain at its own decoded digit. The stopping
    counts are read from the linked table of 67 copies of 15. -/
theorem runDigits (l : Layout r) (e : Env r z s.mem pk) (v : ListAt r z s.mem ptr ds)
    (pc : t.rip=BitVec.ofNat 64 r.q.code.entry)
    (h4 : t.regs 4=BitVec.ofNat 64 (z.sp-8)) (h7 : t.regs 7=BitVec.ofNat 64 (z.seed+Seed.smallAt r.n))
    (h6 : t.regs 6=BitVec.ofNat 64 (z.sp+r.buf)) (h2 : t.regs 2=BitVec.ofNat 64 r.l)
    (h1 : t.regs 1=BitVec.ofNat 64 ptr) (h8 : t.regs 8=BitVec.ofNat 64 r.l) (h9 : t.regs 9=0x200494#64)
    (mt : t.mem=(s.mem.writeLE z.sp 8 67).writeLE (z.sp-8) 8 r.after) :
    ReachesRet image (BitVec.ofNat 64 r.after) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(z.sp-3880,z.sp+8),(z.sp+r.buf,z.sp+r.slot)] ∧
      ∀ j,j<r.l → outBytes u.mem (here r z j) 64=
        Portable.transform (Seed.short pk r.n) r.n (outBytes s.mem (here r z j) 64) ds[j]! 15 := by
  have a := l.known.shape
  have fr := l.dist
  have b := l.fits
  have read : Seed.smallAt r.n+32≤96+r.n := a.read
  have frame := a.frame
  have cap : r.l≤67 := a.cap
  have lo := e.lo
  have hi := e.hi
  have sb := e.seedTop
  have ne := e.seedAway
  have vb : r.vec+24=r.buf := rfl
  have d := v.hi
  obtain ⟨bot,got,ce⟩ := bounds
  let x := {s with mem:=s.mem.writeLE z.sp 8 67}
  have f : MemFrame s.mem x.mem [(z.sp,z.sp+8)] := memFrame_writeLE' _ _ _ _
  have ex := e.keep l (f.mono (by simp [work];intros;omega))
  have mem : x.mem.readLE z.sp 8=67 := by simp only [x,readLE_writeLE_self]
  have ac : x.mem.accessible (z.seed+Seed.smallAt r.n) 32 false :=
    accessible_mono _ ex.seedRd (by omega) (by omega)
  have arg := Portable.call a.real x t z.sp (z.sp+r.buf) r.l ptr 0x200494 (z.seed+Seed.smallAt r.n)
    r.l 67 r.after pc h4 h7 h6 h2 h1 h8 h9 mt mem (Nat.le_refl _) cap (by omega) (by decide) a.pos
    (by omega) (by omega) (by omega) e.align l.after (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (ex.wr (by omega) (by omega)) (ex.wr (by omega) (by omega))
    ((f.accessible _ _ _).trans v.rd) (accessible_mono _ ex.const.rom.read (by decide) (by omega))
    ac ex.const ex.cached.first (Seed.short_len _ _)
  refine arg.mono ?_
  rintro u ⟨u4,gu,fu,out⟩
  refine ⟨u4,gu,f.trans fu (by simp;intros;omega),?_⟩
  intro j hj
  have h := out j hj
  have jv : j<ds.length := by rw [v.size];exact hj
  rw [bytes_frame f _ _ (by simp;omega),Keys.const15 ex.const.rom _ (by omega),
    f.readLE _ _ (by simp;omega),v.vals _ jv,← getElem!_pos ds j jv] at h
  exact h

end Sha.Recover
end HarnessX86.Process
