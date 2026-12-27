import HarnessX86.OState32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S32
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA256 (Word compress blockAt)
open Digest.D32 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

theorem publish (s : State) (z : Args) (pc : s.rip=0x20bbb8#64)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (dst : s.mem.readLE (z.sp+96) 8=z.d)
    (e : Space z 416 32 s.mem) (b : Live s v) (hv : v.length=8) :
    ReachesRet image 0x20bbf0 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem [(z.d,z.d+32)] ∧
      outBytes t.mem z.d 32=serialize v := by
  have raw : ReachesRet image 0x20bbf0 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.mem=Portable.emit s.mem z.d v 8 := by
    obtain ⟨r13,r5,r15,r8,r14,r9,r12,r3⟩ := b
    have hi := e.top
    have dh := e.outHi
    have hw := e.out
    have hr := e.wr (a:=z.sp) (n:=104) (by omega) (by omega)
    janus64_run until [0x20bbf0]
    simp only [Portable.emit,Portable.wordBE,Seed.trim32,Thash.rev_4]
    try rfl
  refine raw.mono ?_
  rintro t ⟨t4,mt⟩
  rw [mt]
  refine ⟨t4,Portable.emit_frame _ _ _ 8,?_⟩
  have ht : outBytes (Portable.emit s.mem z.d v 8) z.d 32=(serialize v).take 32 :=
    Portable.emit_out _ _ _ 8 (by omega)
  rw [ht,List.take_of_length_le (by rw [Digest.D32.ser_len,hv];decide)]


end Sha.Stream.S32
end HarnessX86.Process
