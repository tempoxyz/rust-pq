import HarnessX86.OState64
import HarnessX86.OReturn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S64
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

theorem publish (s : State) (z : Args) (pc : s.rip=0x211da4#64)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (dst : s.mem.readLE (z.sp+136) 8=z.d)
    (e : Space z 208 64 s.mem) (b : Bank s.mem (z.sp+64) v) (hv : v.length=8) :
    ReachesRet image 0x211e0b s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem [(z.d,z.d+64)] ∧
      outBytes t.mem z.d 64=serialize v := by
  have raw : ReachesRet image 0x211e0b s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.mem=Thash.emit s.mem z.d v 8 := by
    obtain ⟨a,b,c,d,f,g,h,j⟩ := W64.bank_eight b hv
    simp only [Nat.add_assoc,Nat.reduceAdd] at b c d f g h j
    have hi := e.top
    have dh := e.outHi
    have hw := e.out
    have hr := e.wr (a:=z.sp) (n:=144) (by omega) (by omega)
    janus64_run until [0x211e0b]
    all_goals rfl
  refine raw.mono ?_
  rintro t ⟨t4,mt⟩
  rw [mt]
  refine ⟨t4,Thash.emit_frame _ _ _ 8,?_⟩
  rw [Thash.emit_out _ _ _ 8 (by omega),List.take_of_length_le (by rw [Digest.D64.ser_len,hv];decide)]

end Sha.Stream.S64
end HarnessX86.Process
