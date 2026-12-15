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

def Flip (q : Variant) :=
  ∀ (s t : State) (z : Args) (ad : Spec.Adrs), t.rip=BitVec.ofNat 64 q.after →
    before z s t ad → ad.tree<2^64 → ad.keypair<2^32 → z.sp%16=0 →
    z.sp+4304≤2^47 → t.mem.accessible z.sp 4304 true →
    ReachesRet image (BitVec.ofNat 64 q.loop) t fun u =>
      retained z s u ∧ preparing q z ad u 0 ∧ u.mem=t.mem.writeLE (z.sp+4240) 16 0

macro "flip_sk " v:term " toPC " k:term : tactic => `(tactic| (
  intro s t z ad pc r ht hp al hi hw
  obtain ⟨⟨h0,h3,h4,h5,h12,h13,h14⟩,h6,h1,h2,h7,x0⟩ := r
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp only [$v:term] at pc ⊢
  janus64_run [align,al] until [$k:term]
  refine ⟨⟨h0,h3,h4,h5,h12,h13,h14⟩,h1,rfl,h6,?_,?_,rfl,fun _ => x0⟩
  · have h32 : revBytesNat 4 ad.keypair < 2^32 := rev_bound _ _
    simp [setRegF, Nat.mod_eq_of_lt (show ad.keypair<4294967296 from hp)]
    bv_omega
  · simp [setRegF];bv_omega))

theorem flip16 : Flip q16 := by flip_sk q16 toPC 0x20a2e0
theorem flip24 : Flip q24 := by flip_sk q24 toPC 0x210680
theorem flip32 : Flip q32 := by flip_sk q32 toPC 0x216d60
end Sha.Keys
end HarnessX86.Process
