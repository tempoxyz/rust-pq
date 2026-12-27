import HarnessX86.VCut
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

theorem parseOf {a k h hp len md nb lb : Nat} (g : CutFacts v) (nb8 : nb ≤ 8) (md64 : md ≤ 64)
    (fits : md+nb+lb ≤ len) (b : TreeField v a k h hp len md nb) (c : LeafField v a k h hp len md nb lb) :
    Parse v a k h hp len md nb lb := by
  intro s sp ptr par w fs pc h4 hx lo hi wr up rd th p8 p4 kt src ln cap ok
  refine chain (b s sp ptr par w fs pc h4 hx lo hi wr up rd th p8 p4 kt src ln cap ok) ?_
  rintro t tp ⟨mid,mt⟩
  obtain ⟨ft,dp,_,no,_,_,_,_,below,_⟩ := g s.mem sp ptr md (by omega) md64
  rw [← mt] at ft dp
  have bt : field s.mem (ptr+md) nb < 2^64 :=
    Nat.lt_of_lt_of_le (fieldLt _ _ _) (Nat.pow_le_pow_right (by decide : 0 < 256) nb8)
  refine (c t sp ptr w fs _ tp mid bt hi ((ft.accessible _ _ _).trans wr)
    ((ft.readLE _ _ no).trans p8) ((ft.readLE _ _ (no.of_sub (by omega) (by omega))).trans p4) dp
    (by omega) ((ft.accessible _ _ _).trans ok)).mono ?_
  rintro u ⟨u4,u8,lu,hu,mu,mem⟩
  rw [field,bytes_frame ft _ _ (below _ _ (by omega))] at u8
  exact ⟨u4,u8,lu,hu,mu,mem.trans mt⟩

theorem maskTrim (T n : Nat) (b : T < 2^64) (h : n ≤ 64) :
    BitVec.ofNat 64 T <<< (64-n) >>> (64-n) = BitVec.ofNat 64 (T%2^n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt b]
  have e : 2^64 = 2^n * 2^(64-n) := by rw [← Nat.pow_add];congr 1;omega
  rw [e,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))).symm

end Verify
end HarnessX86.Process
