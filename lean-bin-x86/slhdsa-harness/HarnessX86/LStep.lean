import HarnessX86.LConfig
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

def loading (r : Shape) (z : Args) (s : State) (i : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs r.sr=BitVec.ofNat 64 z.sig ∧
  s.regs r.kr=BitVec.ofNat 64 z.kp ∧ s.regs r.br=BitVec.ofNat 64 (revBytesNat 8 z.tree) ∧
  s.regs (if r.n=32 then 6 else 7)=BitVec.ofNat 64 z.layer ∧
  s.regs (if r.n=32 then 0 else 1)=BitVec.ofNat 64 (revBytesNat 4 z.kp) ∧
  s.regs (if r.n=16 then 6 else 2)=BitVec.ofNat 64 (16777216*i) ∧
  s.regs (if r.n=16 then 14 else 12)=BitVec.ofNat 64 (i*r.n) ∧
  s.regs (if r.n=16 then 2 else if r.n=24 then 0 else 3)=BitVec.ofNat 64 (r.sigLen z) ∧
  (r.n=16 → s.xmm 0=0#128 ∧ s.regs 13=BitVec.ofNat 64 (r.sigLen z)) ∧
  (r.n=24 → s.regs 13=BitVec.ofNat 64 (here r z i))

def Write (r : Shape) :=
  ∀ (s : State) (z : Args) (i : Nat), i<r.l →
    s.rip=BitVec.ofNat 64 r.start → loading r z s i → z.layer<2^32 →
    i*r.n<r.sigLen z → r.sigLen z<2^32 →
    z.sp+r.slot≤2^47 → z.sig+r.sigLen z≤2^47 →
    (z.sp+r.slot≤z.sig ∨ z.sig+r.sigLen z≤z.sp) →
    s.mem.accessible (here r z i) 64 true → s.mem.accessible (source r z i) r.n false →
    ReachesRet image (BitVec.ofNat 64 (if i+1=r.l then r.done else r.start)) s fun t =>
      loading r z t (i+1) ∧
      t.mem=Keys.fillBlock r.q s.mem (here r z i) (source r z i) z.address i 0

end Sha.Recover
end HarnessX86.Process
