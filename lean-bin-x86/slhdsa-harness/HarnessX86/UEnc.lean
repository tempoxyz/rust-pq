import HarnessX86.UStage
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def Address (w : Format) :=
  ∀ (s t : State) (z : Args), t.rip=BitVec.ofNat 64 w.cleared →
    t.regs 4=BitVec.ofNat 64 z.sp → Home w z s t → Inputs w z t →
    z.sp+w.r≤2^47 → z.addr+28≤2^47 → z.sk+4288≤2^47 →
    t.mem.accessible (z.sp+w.buf) 22 true → t.mem.accessible z.addr 28 false →
    ReachesRet image (BitVec.ofNat 64 w.start) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ Home w z s u ∧ Reading w z u ∧
      u.mem=encAddr t.mem (z.sp+w.buf) z.addr

theorem addr16 : Address u16 := by
  intro s t z pc h4 hold r hs ha hk hw hr
  simp [u16,q16,Portable.b16,Variant.n,Inputs,Format.r] at r pc hs hw ⊢
  obtain ⟨r1,r2⟩ := r
  janus64_run until [0x20ace4]
  refine ⟨?_,?_,?_⟩
  · simp [Home,u16,q16,Portable.b16,Variant.n,setRegF] at hold ⊢
    exact hold
  · simp [Reading,Variant.n,setRegF,r1] <;> bv_omega
  · simp [encAddr,Nat.add_assoc,trim_4,rev_4]

theorem addr24 : Address u24 := by
  intro s t z pc h4 hold r hs ha hk hw hr
  simp [u24,q24,Portable.b24,Variant.n,Inputs,Format.r] at r pc hs hw ⊢
  obtain ⟨r1,r2⟩ := r
  janus64_run until [0x2112d0]
  refine ⟨?_,?_,?_⟩
  · simp [Home,u24,q24,Portable.b24,Variant.n,setRegF] at hold ⊢
    exact hold
  · simp [Reading,Variant.n,setRegF] <;> bv_omega
  · simp [encAddr,Nat.add_assoc,trim_4,rev_4]

theorem addr32 : Address u32 := by
  intro s t z pc h4 hold r hs ha hk hw hr
  simp [u32,q32,Portable.b32,Variant.n,Inputs,Format.r] at r pc hs hw ⊢
  obtain ⟨r1,r2,r3⟩ := r
  janus64_run until [0x217b00]
  refine ⟨?_,?_,?_⟩
  · simp [Home,u32,q32,Portable.b32,Variant.n,setRegF] at hold ⊢
    exact hold
  · simp [Reading,Variant.n,setRegF,r3] <;> bv_omega
  · simp [encAddr,Nat.add_assoc,trim_4,rev_4]

end Sha.Thash
end HarnessX86.Process
