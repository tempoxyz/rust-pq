import HarnessX86.OWrite32
import HarnessX86.OWrite64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

variable {pad : Bool}

theorem byte (h : Real q) (pad : Bool) : Byte q pad := by
  rcases h with rfl|rfl <;> cases pad
  · exact byte32M
  · exact byte32Z
  · exact byte64M
  · exact byte64Z

def pushed (xs : Bytes) (pad : Bool) := xs ++ [if pad then 0#8 else 128#8]

theorem insert (h : Real q) (e : Space q z s.mem) (b : data q z s.mem ptr cap off xs 0)
    (size : xs.length<256) (b0 : Bool)
    (pc : s.rip=BitVec.ofNat 64 (checkPC q pad b0)) (h0 : s.regs 0=BitVec.ofNat 64 cap)
    (st : Have q z t0 s ptr cap xs.length pad) (bk : backup q z t0 s.mem)
    (sum : tally q z s.mem (subtotal z pad)) :
    ReachesRet image (BitVec.ofNat 64 (next q pad (xs.length+1))) s fun t =>
      MemFrame s.mem t.mem (side q z) ∧
      ∃ ptr' cap' off', data q z t.mem ptr' cap' off' (pushed xs pad) 0 ∧
        written q z t0 t cap' (xs.length+1) pad := by
  have l := shape h
  have top := Buffer.floor.2.1
  have lo := e.lo
  have ds := (e.place l).2.2
  refine chain (one h e b size b0 pc h0 st bk sum) ?_
  rintro t tp ⟨ft,ptr',cap',off',bt,v⟩
  have et := e.pass ft
  have fit := bt.fits
  have bd := bt.range (by omega)
  refine (byte h pad t t0 z ptr' cap' xs.length tp v bt.vec.pointer (backup.pass h bk e ft)
    (tally.pass h sum e ft) size e.max e.countOk e.hi (et.wr (by omega) (by omega))
    (by omega) (bt.rangeWrite (by decide))).mono ?_
  rintro u ⟨wu,mu⟩
  have out : data q z u.mem ptr' cap' off' (pushed xs pad) 0 ∧
      MemFrame t.mem u.mem (changed (q.d z) z.origin) := by
    rw [mu]
    cases pad
    · exact append80 bt ds
    · exact zeros_one bt ds
  exact ⟨ft.trans out.2 (by simp [side,changed];intros;omega),ptr',cap',off',out.1,wu⟩

end Sha.Tail
end HarnessX86.Process
