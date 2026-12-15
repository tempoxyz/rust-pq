import HarnessX86.QConfig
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

def paint (m : Memory) (sp v : Nat) : Nat → Memory
  | 0 => m
  | k+1 => (paint m sp v k).writeLE (sp+(25+64*k)) 1 v

def Mark (q : Variant) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 q.tags →
    s.regs 4=BitVec.ofNat 64 sp → sp+4304≤2^47 → s.mem.accessible sp 4304 true →
    ReachesRet image (BitVec.ofNat 64 q.sent) s fun t =>
      t.regs=s.regs ∧ t.mem=paint s.mem sp (s.regs 0 |>.setWidth 8 |>.toNat) q.l

theorem paint_frame (m : Memory) (sp v k : Nat) :
    MemFrame m (paint m sp v k) [(sp+16,sp+16+64*k)] := by
  induction k with
  | zero => exact MemFrame.refl _ _
  | succ k ih =>
    rw [paint]
    exact memFrame_write_in (ih.mono (by simp;intros;omega)) _ _ _ (by simp;intros;omega)

end Sha.Keys
end HarnessX86.Process
