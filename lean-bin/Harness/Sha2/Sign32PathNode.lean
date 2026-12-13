import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Wots
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.Kg32Top
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

/-- Sibling at height j on the authentication path of the selected leaf. -/
def authNode (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (j : Nat) :=
  xmssS pk sk layer tree j (BitVec.ofNat 32 (kp.toNat / 2^j ^^^ 1))

def pathSig (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (j : Nat) :=
  wotsBytes pk sk msg layer tree kp ++ (List.range j).flatMap (authNode pk sk layer tree kp)

theorem pathAdd (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (j : Nat) :
    (pathSig pk sk msg layer tree kp (j+1)) = (pathSig pk sk msg layer tree kp j) ++ (authNode pk sk layer tree kp j) := by
  simp only [pathSig,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]

theorem authLength (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (j : Nat) : (authNode pk sk layer tree kp j).length = 32 :=
  xmssS_length ..

theorem pathLength (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (j : Nat) (hmsg : msg.length = 32) :
    (pathSig pk sk msg layer tree kp j).length = 2144+32*j := by
  induction j with
  | zero => simpa only [pathSig,List.range_zero,List.flatMap_nil,List.append_nil,Nat.mul_zero,
      Nat.add_zero] using wotsLength pk sk msg layer tree kp hmsg
  | succ j ih =>
    rw [pathAdd,List.length_append,authLength,ih];omega

theorem pathAgrees (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (hl : p.lgw = 4)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hpk : pk.length = 32) (hsk : sk.length = 32) (hmsg : msg.length = 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hkp : kp.toNat < 2^p.hp) (hhp : p.hp ≤ 9) :
    (pathSig pk sk msg layer tree kp p.hp) = Spec.xmssSign p msg sk kp.toNat pk adrs := by
  rw [pathSig,signature_eq p hf hn hl _ _ _ _ _ _ hpk hsk hmsg adrs hla htr,Spec.xmssSign]
  apply congrArg (_ ++ ·)
  apply flatMap_range_congr
  intro j hj
  have b := div_xor_lt kp.toNat j (p.hp-j) (by omega)
    (by rw [Nat.add_sub_of_le (by omega : j ≤ p.hp)];exact hkp)
  have small : 2^(p.hp-j) ≤ 2^32 := Nat.pow_le_pow_right (by decide) (by omega)
  have fit := Nat.mul_le_mul_right (2^j) b
  rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : j ≤ p.hp)] at fit
  have v := ofNat_toNat32 (kp.toNat / 2^j ^^^ 1) (by omega)
  rw [authNode,xmssS_eq_spec p hf hn hl pk sk hpk hsk layer tree adrs hla htr _ _ ?_,v]
  rw [v];exact Nat.le_trans fit (Nat.pow_le_pow_right (by decide) (by omega))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 24000000 in
theorem computeNode (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (j : Nat) (hsk : sk.length = 32) (hj : j < 9)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223460#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer)
    (next : ∀ t : State, t.pc = 0x223484#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       ((s.sp + 616#64) ↦ₛ (authNode pk sk layer tree kp j)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗ F) post := by
  have sz : xFrame j ≤ 20480 := by unfold xFrame wotsFrame skbFrame;omega
  have kp64 : BitVec.zeroExtend 64 kp = BitVec.ofNat 64 kp.toNat := by bv_omega
  rw [kp64] at x29
  have hcode := sign32_hasCode
  wp_sym_steps 9
  rw [Bank,splitWork s.sp _ sz]
  refine Harness.Sha2.Sched.pre_eq ?_ (Xmss32.call_xmss j (Xmss32.xmss_ok hms hmc j)
    _ (s.sp + 616#64) (s.sp + 256#64) (s.sp + 376#64) sk pk layer tree
    (BitVec.ofNat 32 (kp.toNat / 2^j ^^^ 1)) hsk (by omega)
    (stackFrameAt (s.sp - BitVec.ofNat 64 (xFrame j)) (20480 - (xFrame j)) ∗ F) 0x223484#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm,xr_val kp.toNat j kp.isLt (by omega : j < 32)]
    bv_omega
  · simp [wp_norm] <;> bv_omega
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> bv_omega
  intro t tp tr ta ts ct
  have c : CalleeSavedPreserved s t := by simpa only [CalleeSavedPreserved,wp_norm] using ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts) (Signing.saved c))
  rw [Bank,splitWork s.sp _ sz]
  simp only [authNode,wp_norm];try frame_perm

end Harness.Sha2.Sign32
