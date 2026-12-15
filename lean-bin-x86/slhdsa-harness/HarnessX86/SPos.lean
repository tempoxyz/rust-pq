import HarnessX86.SSpec
import HarnessX86.SEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Position (v : S) : Prop :=
  ∀ (s : State) (sp i a d j : Nat), s.rip = BitVec.ofNat 64 v.path →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 2 = BitVec.ofNat 64 i →
    s.regs v.jr = BitVec.ofNat 64 j → s.regs v.down = BitVec.ofNat 64 (a-j) →
    i < 35 → j < a → a ≤ 14 → d < 2^a →
    sp+v.save ≤ 2^47 → s.mem.accessible sp v.save true →
    s.mem.readLE (sp+v.digit) 4 = d →
    ReachesRet image (BitVec.ofNat 64 v.start) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 2 = BitVec.ofNat 64 (pos a i d j) ∧
      t.mem = s.mem

macro "sf_pos " v:term " until " pc:num bad:num : tactic => `(tactic| (
  intro s sp i a d j hp h4 h2 hj hw il jl al dl hi wr hd
  have sm := Forest.indexBound (a-j) i _ (by omega) il (sibBound dl jl)
  have maxD := Nat.pow_le_pow_right (by decide : 0<2) al
  unfold Forest.index sib at sm
  simp only [$v:term] at hi wr hd hj hw
  janus64_run until [$pc,$bad]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals
    rename_i hbr
    have nz : (a-j)%32 ≠ 0 := by omega
    try exact False.elim (nz (by assumption))
    have u := Nat.div_le_self d (2^j)
    have q : (d / 2^j ^^^ 1) < 4294967296 := by omega
    have lo : (d / 2^j) < 4294967296 := by omega
    have jj := Nat.mod_eq_of_lt (by omega : j<32)
    have aj := Nat.mod_eq_of_lt (by omega : a-j<32)
    have loo := Nat.mod_eq_of_lt (by omega : d / 2^j < 18446744073709551616)
    try
      have h : j=0 := by omega
      subst j
      simp only [Nat.pow_zero,Nat.div_one] at sm q lo loo aj
    try
      refine ⟨by simp [saved,setRegF],?_⟩
      apply BitVec.eq_of_toNat_eq
    simp only [pos,sib,Forest.index,BitVec.toNat_xor,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
      Nat.reducePow,Nat.mod_eq_of_lt (by omega : d<4294967296),Nat.mod_eq_of_lt (by omega : d<18446744073709551616),
      Nat.mod_eq_of_lt (by omega : i<4294967296),Nat.mod_eq_of_lt (by omega : i<18446744073709551616),
      Nat.mod_eq_of_lt lo,jj,aj,loo,
      Nat.pow_zero,Nat.div_one,Nat.reduceMod] at hbr ⊢
    omega))

theorem pos16 : Position s16 := by sf_pos s16 until 0x21a239 0x21a2e5
theorem pos24 : Position s24 := by sf_pos s24 until 0x21dde9 0x21deb2
theorem pos32 : Position s32 := by sf_pos s32 until 0x221729 0x2217f1

end SignF
end HarnessX86.Process
