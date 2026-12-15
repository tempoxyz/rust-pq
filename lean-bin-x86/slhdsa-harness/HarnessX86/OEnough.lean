import HarnessX86.OCount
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

theorem enough32 : Enough short := by
  intro s t0 z n cap pc r b hc le bd ht su hi hw
  simp [ended,marked,live,savedT,backup,Kind.d,Kind.pre,Job.sum,short] at pc r b hc hi hw
  obtain ⟨h4,h10,⟨sv,h2,h8,h9⟩,h6⟩ := r
  have pv := b.1
  change ReachesRet image (BitVec.ofNat 64 (if cap<n+8 then 0x20bd2b else 0x20ba58)) s _
  janus64_run until [0x20bd2b,0x20ba58,0x20bd17,0x20bd21]
  all_goals try (exfalso;apply hbr;simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add,BitVec.toNat_ofNat];omega)
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    simp [countRegs,live32,saved,short,setRegF,h4,h10,h8,h9,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15]
    all_goals first | assumption | (bv_omega;done) | skip

theorem enough64 : Enough long := by
  intro s t0 z n cap pc r b hc le bd ht su hi hw
  simp [ended,marked,live,savedT,backup,Kind.d,Kind.pre,Job.sum,long] at pc r b hc hi hw
  obtain ⟨h4,h12,⟨h14,h3⟩,h5⟩ := r
  change ReachesRet image (BitVec.ofNat 64 (if cap<n+16 then 0x211eca else 0x211d27)) s _
  janus64_run until [0x211eca,0x211d27,0x211ec0]
  all_goals try (exfalso;apply hbr;simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add,BitVec.toNat_ofNat];omega)
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    simp [countRegs,live32,long,setRegF,h4,h12]
    all_goals first | assumption | (bv_omega;done) | skip

end Sha.Tail
end HarnessX86.Process
