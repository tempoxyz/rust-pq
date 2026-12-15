import HarnessX86.QStep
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

def retained (z : Args) (s t : State) :=
  t.regs 0=BitVec.ofNat 64 z.ctx ∧ t.regs 3=BitVec.ofNat 64 z.dst ∧
  t.regs 4=BitVec.ofNat 64 z.sp ∧ t.regs 5=s.regs 5 ∧
  t.regs 12=s.regs 12 ∧ t.regs 13=s.regs 13 ∧ t.regs 14=BitVec.ofNat 64 z.addr

theorem retained.next (r : retained z s t) (b : Kept t u) : retained z s u :=
  ⟨b.1.trans r.1,b.2.1.trans r.2.1,b.2.2.1.trans r.2.2.1,b.2.2.2.1.trans r.2.2.2.1,
    b.2.2.2.2.1.trans r.2.2.2.2.1,b.2.2.2.2.2.1.trans r.2.2.2.2.2.1,b.2.2.2.2.2.2.trans r.2.2.2.2.2.2⟩

def before (z : Args) (s t : State) (ad : Spec.Adrs) :=
  retained z s t ∧ t.regs 6=BitVec.ofNat 64 z.sk ∧ t.regs 1=BitVec.ofNat 64 (ad.layer%256) ∧
  t.regs 2=BitVec.ofNat 64 ad.tree ∧ t.regs 7=BitVec.ofNat 64 ad.keypair ∧ t.xmm 0=0#128

def pushSet := [3,14,15]

def Enter (q : Variant) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 q.entry →
    s.regs 4=BitVec.ofNat 64 (z.sp+4328) → argRegs z s →
    z.sp+4336≤2^47 → z.addr+28≤2^47 → (z.sp+4336≤z.addr ∨ z.addr+28≤z.sp) →
    s.mem.accessible z.sp 4336 true → s.mem.accessible z.addr 28 false →
    ReachesRet image (BitVec.ofNat 64 q.zero) s fun t =>
      before z s t (adrs s.mem z.addr) ∧ t.mem=(spill s (z.sp+4304) pushSet).writeLE (z.sp+208) 8 0

macro "start_sk " v:term " toPC " k:term : tactic => `(tactic| (
  intro s z pc h4 r hs ha hne hw hr
  obtain ⟨h7,h6,h2,h1⟩ := r
  simp only [$v:term] at pc ⊢
  janus64_run until [$k:term]
  refine ⟨?_,rfl⟩
  have kp : s.mem.readLE (z.addr+16) 4<2^32 := readLE_lt _ _ _
  have ly : s.mem.readLE (z.addr+8) 1<2^8 := readLE_lt _ _ _
  simp [before,retained,adrs,lowByte,setRegF,setXmmF,h7,h6,h2,h1]
  all_goals repeat' first | assumption | constructor | bv_omega))

theorem enter16 : Enter q16 := by start_sk q16 toPC 0x209a82
theorem enter24 : Enter q24 := by start_sk q24 toPC 0x20fe22
theorem enter32 : Enter q32 := by start_sk q32 toPC 0x216502
end Sha.Keys
end HarnessX86.Process
