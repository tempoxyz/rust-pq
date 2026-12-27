import HarnessX86.VLaunch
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

theorem maskSmall (h T : Nat) (b : h ≤ 9) (bt : T < 2^64) :
    (BitVec.ofNat 64 T &&& BitVec.ofNat 64 (2^h-1)) = BitVec.ofNat 64 (T%2^h) := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) b
  have := Nat.mod_lt T (Nat.two_pow_pos h)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bt,Nat.mod_eq_of_lt (by omega : 2^h-1<2^64),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : T%2^h < 2^64)]

theorem upTree (h T : Nat) (bt : T < 2^64) :
    BitVec.ofNat 64 T >>> h = BitVec.ofNat 64 (T >>> h) := by
  have := Nat.shiftRight_le T h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bt,
    Nat.mod_eq_of_lt (by omega)]

def Advance (v : V) : Prop :=
  ∀ (s : State) (sp baseS w i x T h d : Nat), s.rip = BitVec.ofNat 64 v.advance →
    s.regs 4 = BitVec.ofNat 64 sp → waitRegs v s baseS w i x T → i < d → d ≤ 22 →
    T < 2^64 → 0 < h → h ≤ 9 → sp+v.frame ≤ 2^47 → s.mem.accessible sp v.frame true →
    s.mem.readLE (sp+v.mask) 8 = 2^h-1 → s.mem.readLE (sp+v.shift) 8 = h →
    s.mem.readLE (sp+v.dl) 8 = d →
    ReachesRet image (BitVec.ofNat 64 (if i+1=d then v.test else v.loop)) s fun t =>
      live v t sp baseS w (i+1) x (T >>> h) (T%2^h) ∧ t.mem = s.mem

macro "v_advance " a:term " to " p:num q:num bad:num : tactic => `(tactic| (
  rintro s sp baseS w i x T h d pc h4 ⟨hs,hw,hi,ht,hx⟩ lt high bt pos bh top wr hm sh hd
  have small : T%2^h < 2^32 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bh
    have := Nat.mod_lt T (Nat.two_pow_pos h)
    omega
  have e := maskSmall h T bh bt
  have clearH : (BitVec.ofNat 64 (T%2^h) >>> 32).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat];omega
  simp [$a:term,V.frame,V.shift] at hs hw hi top wr hm sh hd ⊢
  janus64_run [e] until [$p,$q,$bad]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    all_goals simp [live,keeper,setRegF,h4,hs,hw,hx,hi,Nat.mod_eq_of_lt (by omega : h < 64),upTree _ _ bt]))

theorem advance16 : Advance v16 := by v_advance v16 to 0x22466b 0x2245f0 0x22468a
theorem advance24 : Advance v24 := by v_advance v24 to 0x224be0 0x224b50 0x224d4a
theorem advance32 : Advance v32 := by v_advance v32 to 0x225314 0x225280 0x2254f5

end Verify
end HarnessX86.Process
