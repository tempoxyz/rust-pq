import HarnessX86.VForm
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

/-- The shift/mask and the checked downcast of the leaf. -/
theorem smallMask : ∀ h, h < 10 →
    ~~~(18446744073709551615#64 <<< h) = BitVec.ofNat 64 (2^h-1) := by decide +kernel

abbrev V.keepHp (v : V) := if v.n=24 then 3 else 14

def latch (v : V) (s : State) (w fs a T : Nat) :=
  s.regs v.xr = BitVec.ofNat 64 w ∧ s.regs 15 = BitVec.ofNat 64 fs ∧
  s.regs v.ar = BitVec.ofNat 64 a ∧ s.regs 5 = BitVec.ofNat 64 T

def Leaf (v : V) : Prop :=
  ∀ (s : State) (sp w fs a md T L h : Nat), s.rip = BitVec.ofNat 64 v.leaf →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 8 = BitVec.ofNat 64 L →
    latch v s w fs a T → (v.n≠16 → s.regs v.keepHp = BitVec.ofNat 64 h) →
    (v.n≠32 → s.regs 12 = BitVec.ofNat 64 md) →
    s.mem.readLE (sp+v.hp) 8 = h → sp+v.frame ≤ 2^47 → s.mem.accessible sp v.frame true →
    h ≤ 9 → 0 < h → L < 2^64 →
    ReachesRet image (BitVec.ofNat 64 v.form) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ ready v t w fs T (L%2^h) ∧ t.regs v.ar = BitVec.ofNat 64 a ∧
      (v.n≠32 → t.regs 12 = BitVec.ofNat 64 md) ∧
      t.mem = (s.mem.writeLE (sp+v.shift) 8 h).writeLE (sp+v.mask) 8 (2^h-1)

theorem noOverflow (h L : Nat) (b : h ≤ 9) :
    (BitVec.ofNat 64 (L%2^h) >>> 32).toNat = 0 := by
  have := Nat.pow_le_pow_right (by decide : 0<2) b
  have := Nat.mod_lt L (Nat.two_pow_pos h)
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow];omega

theorem lowZero (x : BitVec 64) : (x <<< 32).setWidth 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_zero];omega

macro "v_leaf " a:term " to " endpc:num bad:num : tactic => `(tactic| (
  rintro s sp w fs a md T L h pc h4 h8 ⟨hx,h15,ha,ht⟩ keep hold hp top wr bh ph bl
  have hmask := smallMask h (by omega)
  have low := maskSmall h L bh bl
  have hs : h &&& 63 = h := by rw [show 63 = 2^6-1 by decide,Nat.and_two_pow_sub_one_eq_mod];omega
  simp [V.keepHp,$a:term,V.frame] at hx ha keep hold hp top wr
  have hmod : h%64 = h := by omega
  have clearH := noOverflow h L bh
  have size : (BitVec.ofNat 64 (2^h-1)).toNat = 2^h-1 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) bh
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  janus64_run [hmask,low,hs,hmod,clearH,lowZero] until [$endpc,$bad]
  all_goals try (exfalso; omega)
  all_goals simp [ready,$a:term,V.shift,setRegF,hx,h15,ht,ha,hmod,hmask,low,clearH,size] at *
  all_goals first | assumption | trivial))

theorem leaf16 : Leaf v16 := by v_leaf v16 to 0x224557 0x22468a
theorem leaf24 : Leaf v24 := by v_leaf v24 to 0x224aa2 0x224d4a
theorem leaf32 : Leaf v32 := by v_leaf v32 to 0x2251c5 0x2254f5

end Verify
end HarnessX86.Process
