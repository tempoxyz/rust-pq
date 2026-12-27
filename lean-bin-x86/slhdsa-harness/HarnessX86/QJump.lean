import HarnessX86.QFront
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

def Common (s t : State) :=
  t.regs 5=s.regs 5 ∧ t.regs 12=s.regs 12 ∧ t.regs 13=s.regs 13

def Placed (z : Args) (s t : State) :=
  t.regs 3=BitVec.ofNat 64 z.dst ∧ t.regs 14=BitVec.ofNat 64 z.addr ∧
  t.regs 15=BitVec.ofNat 64 (z.sp+16) ∧ Common s t

theorem Placed.keep (r : Placed z s t) (h : saved t u) : Placed z s u :=
  ⟨h.r3.trans r.1,h.r14.trans r.2.1,h.r15.trans r.2.2.1,
    h.r5.trans r.2.2.2.1,h.r12.trans r.2.2.2.2.1,h.r13.trans r.2.2.2.2.2⟩

def ToPRF (q : Variant) :=
  ∀ (s t : State) (z : Args), t.rip=BitVec.ofNat 64 q.done → retained z s t →
    8≤z.sp → z.sp+4304≤2^47 → t.mem.accessible (z.sp-8) 16 true →
    ReachesRet image (BitVec.ofNat 64 q.code.entry) t fun u =>
      u.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ u.regs 7=BitVec.ofNat 64 (z.ctx+Seed.smallAt q.n) ∧
      u.regs 6=BitVec.ofNat 64 (z.sp+16) ∧ u.regs 2=BitVec.ofNat 64 q.l ∧
      u.regs 1=0x200388#64 ∧ u.regs 8=67#64 ∧ u.regs 9=0x2005a0#64 ∧
      u.mem=(t.mem.writeLE z.sp 8 67).writeLE (z.sp-8) 8 q.ret ∧ Placed z s u

macro "to_prf " v:term " variant " c:term " atPC " k:term : tactic => `(tactic| (
  intro s t z pc r lo hi hw
  obtain ⟨r0,r3,r4,r5,r12,r13,r14⟩ := r
  simp [Seed.smallAt,Variant.n,Variant.l,$v:term,$c:term] at pc ⊢
  janus64_run until [$k:term]
  simp [Placed,Common,setRegF,r3,r5,r12,r13,r14]
  all_goals repeat' first | constructor | bv_omega))

theorem toPRF16 : ToPRF q16 := by to_prf q16 variant Portable.b16 atPC 0x20a480
theorem toPRF24 : ToPRF q24 := by to_prf q24 variant Portable.b24 atPC 0x210890
theorem toPRF32 : ToPRF q32 := by to_prf q32 variant Portable.b32 atPC 0x216ff0
end Sha.Keys
end HarnessX86.Process
