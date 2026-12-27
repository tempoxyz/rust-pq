import HarnessX86.QLoad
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

def preparing (q : Variant) (z : Args) (ad : Spec.Adrs) (s : State) (i : Nat) :=
  s.regs 1=BitVec.ofNat 64 (ad.layer%256) ∧ s.regs 2=BitVec.ofNat 64 (revBytesNat 8 ad.tree) ∧
  s.regs 6=BitVec.ofNat 64 z.sk ∧ s.regs 7=BitVec.ofNat 64 (revBytesNat 4 ad.keypair) ∧
  s.regs 8=BitVec.ofNat 64 (z.sp+16+64*i) ∧ s.regs 9=BitVec.ofNat 64 (16777216*i) ∧
  (q.n=16 → s.xmm 0=0#128)

def Kept (s t : State) := t.regs 0=s.regs 0 ∧ t.regs 3=s.regs 3 ∧ t.regs 4=s.regs 4 ∧
  t.regs 5=s.regs 5 ∧ t.regs 12=s.regs 12 ∧ t.regs 13=s.regs 13 ∧ t.regs 14=s.regs 14

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1,b.2.2.2.2.2.1.trans a.2.2.2.2.2.1,b.2.2.2.2.2.2.trans a.2.2.2.2.2.2⟩

def Write (q : Variant) :=
  ∀ (s : State) (z : Args) (ad : Spec.Adrs) (i : Nat), i<q.l →
    s.rip=BitVec.ofNat 64 q.loop → preparing q z ad s i →
    z.sp+4304≤2^47 → z.sk+q.n≤2^47 → (z.sp+4304≤z.sk ∨ z.sk+q.n≤z.sp) →
    s.mem.accessible (z.sp+16+64*i) 64 true → s.mem.accessible z.sk q.n false →
    ReachesRet image (BitVec.ofNat 64 (if i+1=q.l then q.done else q.loop)) s fun t =>
      preparing q z ad t (i+1) ∧ Kept s t ∧
      t.mem=fillBlock q s.mem (z.sp+16+64*i) z.sk ad i

end Sha.Keys
end HarnessX86.Process
