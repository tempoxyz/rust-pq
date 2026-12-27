import HarnessX86.ZCut
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

open Verify (smallMask lowZero noOverflow maskSmall)

def postMask (v : Z) (s : State) (sp out a ptr tree leaf : Nat) :=
  s.regs 4=BitVec.ofNat 64 sp ∧ retain v s a out ∧ s.regs 15=BitVec.ofNat 64 tree ∧
  s.regs v.s.leafReg=BitVec.ofNat 64 leaf <<< 32 ∧ (v.n≠16 → s.regs 9=BitVec.ofNat 64 ptr)

def maskMem (v : Z) (m : Memory) (sp h : Nat) :=
  (m.writeLE (sp+v.s.shift) 8 h).writeLE (sp+v.h.mask) 8 (2^h-1)

def Mask (v : Z) : Prop :=
  ∀ (s : State) (sp out a ptr T L h : Nat), s.rip=BitVec.ofNat 64 v.leafPC →
    leafRegs v s sp out a ptr T L → s.mem.readLE (sp+v.s.hp) 8=h → sp+v.s.save≤2^47 →
    s.mem.accessible sp v.s.save true → h≤9 → 0<h → L<2^64 →
    ReachesRet image (BitVec.ofNat 64 v.formPC) s fun t =>
      postMask v t sp out a ptr T (L%2^h) ∧ t.mem=maskMem v s.mem sp h

macro "prf_mask " dst:num " or " bad:num : tactic => `(tactic| (
  rintro s sp out a ptr T L h pc ⟨h4,⟨hr,ho⟩,ht,h7,src⟩ hp top wr bh ph bl
  have hmask := smallMask h (by omega)
  have low := maskSmall h L bh bl
  have hs : h &&& 63=h := by rw [show 63=2^6-1 by decide,Nat.and_two_pow_sub_one_eq_mod];omega
  have hmod : h%64=h := by omega
  have clearH := noOverflow h L bh
  have size : (BitVec.ofNat 64 (2^h-1)).toNat=2^h-1 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) bh
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp at hr ho src hp top wr
  janus64_run [hmask,low,hs,hmod,clearH,lowZero] until [$dst,$bad]
  all_goals try (exfalso;omega)
  all_goals try apply ReachesRet.done rfl
  all_goals simp [postMask,retain,SignF.S.leafReg,setRegF,ht,h4,hr,ho,src,hmod,hmask,low,clearH,size,
    maskMem,SignHT.H.mask,Nat.add_assoc] at *
  all_goals first | assumption | trivial))

theorem mask16 : Mask z16 := by prf_mask 0x2195cf or 0x21a317
theorem mask24 : Mask z24 := by prf_mask 0x21d05f or 0x21dee4
theorem mask32 : Mask z32 := by prf_mask 0x22095f or 0x221826
end PrfMsg
end HarnessX86.Process
