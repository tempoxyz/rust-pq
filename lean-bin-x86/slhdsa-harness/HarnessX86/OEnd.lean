import HarnessX86.OReturn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

variable {z : Args} {frame sz : Nat}

def Ready (z : Args) (localSz pc len : Nat) (s : State) (xs : Bytes) :=
  ReachesRet image (BitVec.ofNat 64 pc) s fun t =>
    t.regs 4=BitVec.ofNat 64 z.sp ∧ savedSlots z s t.mem localSz ∧
    MemFrame s.mem t.mem (z.changes (localSz+56) len) ∧
    (∃ last, z.origin≤last ∧ last≤z.origin+1040 ∧ Pool t.mem last) ∧ outBytes t.mem z.d len=xs

def Done (z : Args) (frame ret len : Nat) (s : State) (xs : Bytes) :=
  ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
    t.regs 4=BitVec.ofNat 64 (z.sp+frame) ∧ saved s t ∧
    MemFrame s.mem t.mem (z.changes frame len) ∧
    (∃ last, z.origin≤last ∧ last≤z.origin+1040 ∧ Pool t.mem last) ∧ outBytes t.mem z.d len=xs

theorem exit {localSz pc : Nat} (r : Return pc localSz) (e : Space z (localSz+56) sz s.mem)
    (ready : Ready z localSz pc sz s xs) (ret : Nat) (ra : s.mem.readLE (z.sp+(localSz+48)) 8=ret)
    (hr : ret<2^47) : Done z (localSz+56) ret sz s xs := by
  have lo := e.low
  have d := e.above
  have top := Buffer.floor.2.1
  refine chain ready ?_
  rintro t tp ⟨t4,sl,ft,b,v⟩
  refine (r s t z ret tp t4 e.top hr ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) sl
    ((ft.readLE _ _ (by simp [Args.changes,Args.frameWrites];omega)).trans ra)).mono ?_
  rintro u ⟨u4,gu,mu⟩
  rw [mu]
  exact ⟨u4,gu,ft,b,v⟩

def Stage (z : Args) (localSz : Nat) :=
  [(z.sp-1400,z.sp+localSz),(Arena.base+z.origin,cursor+8)]

theorem finishWrite {localSz : Nat} (e : Space z (localSz+56) sz s.mem)
    (sl : savedSlots z s t.mem localSz) (f : MemFrame s.mem t.mem (z.frameWrites (localSz+56)))
    (p : Pool t.mem off) (g : MemFrame t.mem u.mem [(z.d,z.d+sz)]) :
    savedSlots z s u.mem localSz ∧ MemFrame s.mem u.mem (z.changes (localSz+56) sz) ∧ Pool u.mem off := by
  have lo := e.low
  have d := e.above
  have top := Buffer.floor.2.1
  have bot : 0x227db0≤bssEnd := by decide
  exact ⟨slots.frame sl g (by simp;omega),f.trans g (by simp [Args.changes,Args.frameWrites];intros;omega),
    p.pass g (by simp;omega) (by simp;omega)⟩

end Sha.Stream
end HarnessX86.Process
