import HarnessX86.MConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree
open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def invoke (z : Args) (ret : Nat) (m : Memory) :=
  (m.writeLE (z.sp-16) 8 z.layer).writeLE (z.sp-24) 8 ret

def Launch (w : M) : Prop :=
  ∀ (s : State) (z : Args) (j : Nat), s.rip=BitVec.ofNat 64 w.head →
    SignChain.fixedStart w.c z s → s.regs w.jr=BitVec.ofNat 64 j →
    z.kp<2^32 → j<9 → 24≤z.sp → z.sp+w.v.save ≤ 2^47 →
    s.mem.accessible (z.sp-24) (24+w.v.save) true →
    s.mem.readLE (z.sp+w.c.layer) 8=z.layer → s.mem.readLE (z.sp+w.c.leaf) 8=z.kp →
    ReachesRet image (BitVec.ofNat 64 w.x.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-24) ∧ saved s t ∧
      X.Regs (node w z) t (SignF.sib z.kp j) j ∧ t.mem=invoke z w.ret s.mem

def Resume (w : M) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 w.ret → s.regs 4 = BitVec.ofNat 64 (sp-16) →
    16≤sp → sp≤2^47 →
    ReachesRet image (BitVec.ofNat 64 w.q.pc) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.mem=s.mem

macro "st_launch " v:term " until " target:num : tactic => `(tactic| (
  rintro s z j pc ⟨h4,ha,ht⟩ hj kp jl lo hi wr ly leaf
  simp [M.v,$v:term] at ha hj hi wr ly leaf
  janus64_run until [$target]
  all_goals try apply ReachesRet.done rfl
  all_goals
    refine ⟨by bv_omega,by simp [saved,setRegF],⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
      (try simp [node,M.q,M.v,invoke,setRegF,ht,h4,ha,hj]) <;> try bv_omega
  all_goals
    have sm : z.kp/2^j < 4294967296 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) kp
    have lim : (z.kp/2^j ^^^ 1) < 2^64 := Nat.xor_lt_two_pow (by omega) (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [SignF.sib,BitVec.toNat_xor,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.reducePow,Nat.reduceMod,
      Nat.mod_eq_of_lt (by omega : j<32),Nat.mod_eq_of_lt (by omega : z.kp<4294967296),
      Nat.mod_eq_of_lt (by omega : z.kp<18446744073709551616),Nat.mod_eq_of_lt sm,
      Nat.mod_eq_of_lt (by omega : z.kp/2^j<18446744073709551616),
      Nat.mod_eq_of_lt (by omega : (z.kp/2^j ^^^ 1)<18446744073709551616)]
    all_goals rw [show j=0 by omega,Nat.pow_zero,Nat.div_one]))

macro "st_ret " pc0:num : tactic => `(tactic| (
  intro s sp pc h4 lo hi
  janus64_run until [$pc0]
  all_goals try apply ReachesRet.done rfl
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem launch16 : Launch m16 := by st_launch m16 until 0x21ba50
theorem resume16 : Resume m16 := by st_ret 0x219e5e
theorem launch24 : Launch m24 := by st_launch m24 until 0x21f1b0
theorem resume24 : Resume m24 := by st_ret 0x21d9b9
theorem launch32 : Launch m32 := by st_launch m32 until 0x222a70
theorem resume32 : Resume m32 := by st_ret 0x2212d7

end SignTree
end HarnessX86.Process
