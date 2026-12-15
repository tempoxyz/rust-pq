import HarnessX86.LPath
import HarnessX86.UBigOut
import HarnessX86.IPair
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

def pending (r : Shape) (z : Args) (s : State) (i idx : Nat) :=
  s.regs 5=BitVec.ofNat 64 (idx/2) ∧ s.regs r.kr=BitVec.ofNat 64 idx ∧
  s.regs r.sr=BitVec.ofNat 64 (z.sig+r.l*r.n+(if r.n=16 then i*r.n else 0)) ∧
  s.regs (if r.n=32 then 13 else 14)=BitVec.ofNat 64 (if r.n=16 then i+1 else i*r.n) ∧
  s.regs (if r.n=32 then 3 else 12)=BitVec.ofNat 64 (if r.n=16 then z.hp else i+1) ∧
  s.regs (if r.n=32 then 12 else 13)=BitVec.ofNat 64
    (if r.n=16 then z.hp else z.sp+(if r.n=24 then 223 else 255))

theorem pending.pass (h : Real r) (f : pending r z s i idx) (g : saved s t) :
    pending r z t i idx := by
  rcases h with rfl|rfl|rfl <;>
    simp only [pending,l16,l24,l32,Shape.n,Keys.Variant.n,Keys.q16,Keys.q24,Keys.q32,
      Portable.b16,Portable.b24,Portable.b32,Nat.reduceEqDiff,ite_true,ite_false,g.r3,g.r5,g.r12,g.r13,g.r14,g.r15]
      at f ⊢ <;> exact f

def result (r : Shape) (z : Args) (m : Memory) (bs : Bytes) :=
  if r.n=16 then outBytes m (z.sp+r.adr) 16=bs
  else ∃ v : List Spec.SHA512.Word, Bank m (z.sp+r.adr) v ∧ v.length=8 ∧ bs=(Digest.D64.serialize v).take r.n

def combined (r : Shape) (z : Args) (m : Memory) (p : Spec.Params) (pk cur : Bytes) (i idx : Nat) :=
  Spec.H p pk (parent z i (idx/2)) (pair idx cur (other r z m i))

def Step (r : Shape) := ∀ (p : Spec.Params) (pk : Bytes) (s : State) (z : Args) (i idx : Nat),
    Params p r → Env r z s.mem pk → s.rip=BitVec.ofNat 64 r.body → pathRegs r z s i idx →
    pathBook r z s.mem → i<z.hp → idx<2^32 →
    ReachesRet image (BitVec.ofNat 64 r.latch) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ pending r z t i idx ∧ MemFrame s.mem t.mem (trail r z) ∧
      result r z t.mem (combined r z s.mem p pk (node r z.sp s) i idx)

def Latch (r : Shape) := ∀ (s : State) (z : Args) (i idx : Nat) (cur : Bytes),
    s.rip=BitVec.ofNat 64 r.latch → s.regs 4=BitVec.ofNat 64 z.sp → pending r z s i idx →
    pathBook r z s.mem → i<z.hp → z.hp≤9 → idx<2^32 → z.sp+r.buf≤2^47 → z.sp%16=0 →
    s.mem.accessible z.sp r.buf true → result r z s.mem cur →
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then r.finish else r.body)) s fun t =>
      pathRegs r z t (i+1) (idx/2) ∧ node r z.sp t=cur ∧ MemFrame s.mem t.mem (trail r z)

end Sha.Recover
end HarnessX86.Process
