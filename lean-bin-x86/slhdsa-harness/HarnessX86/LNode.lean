import HarnessX86.LPath
import HarnessX86.LValue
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
variable {j0 idx h : Nat}

def initMem (r : Shape) (z : Args) (m : Memory) :=
  if r.n=16 then m else if r.n=24 then m.writeLE (z.sp+8) 8 (z.hp*24)
  else (m.writeLE (z.sp+16) 8 (z.hp*32)).writeLE (z.sp+24) 8 (z.hp*32)

def Into (r : Shape) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 r.climb → s.regs 4=BitVec.ofNat 64 z.sp →
    held r z s → 0<z.hp → z.hp≤9 → z.sp+r.buf≤2^47 → s.mem.accessible z.sp r.buf true →
    s.mem.readLE (z.sp+r.ht) 4=z.hp → lengths r z s.mem →
    ReachesRet image (BitVec.ofNat 64 r.body) s fun t =>
      pathRegs r z t 0 z.kp ∧ node r z.sp t=outBytes s.mem (z.sp+r.node) r.n ∧ t.mem=initMem r z s.mem

theorem twoWords (m : Memory) (a : Nat) :
    outBytes m a 16=leBytes (m.readLE a 8) 8 ++ leBytes (m.readLE (a+8) 8) 8 := by
  rw [out_read,out_read,out_join m a 8 8]

theorem threeWords (m : Memory) (a : Nat) :
    outBytes m a 24=leBytes (m.readLE a 8) 8 ++ leBytes (m.readLE (a+8) 8) 8 ++
      leBytes (m.readLE (a+16) 8) 8 := by
  rw [out_join m a 16 8,twoWords,out_read m (a+16)]

theorem fourWords (m : Memory) (a : Nat) :
    outBytes m a 32=leBytes (m.readLE a 8) 8 ++ leBytes (m.readLE (a+8) 8) 8 ++
      leBytes (m.readLE (a+16) 8) 8 ++ leBytes (m.readLE (a+24) 8) 8 := by
  rw [out_join m a 24 8,threeWords,out_read m (a+24)]

end Sha.Recover
end HarnessX86.Process
