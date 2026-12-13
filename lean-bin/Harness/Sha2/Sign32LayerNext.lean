import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32AppendLayer
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy32LayerTail
import Harness.Sha2.Vfy32LayerCall
import Harness.Shake.Sign16Layer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
open Harness.Shake.Ht16 (tree_lsr64 leaf_and64 leaf_hi_zero)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem advanceLayer (s : State) (len g L d T hp : Nat)
    (hL : L < d) (hd : d ≤ 22) (hT : T < 2^64) (hh : hp ≤ 9)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x22368c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 T)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (L+1))
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 d)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 len)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 g)
    (next : ∀ t : State, t.pc = (if L+1=d then 0x223788#64 else 0x223378#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (T >>> hp) →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (T % 2^hp) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (L+1) →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (len+g) → KeepRegsV [19#5, 20#5, 22#5, 23#5, 25#5, 26#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4936#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 (len+g)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4936#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 520#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post := by
  have hcode := sign32_hasCode
  have leaf := leaf_and64 T hp hT (by omega)
  have high := leaf_hi_zero T hp (by omega)
  have tr := tree_lsr64 T hp hT (by omega)
  have tally : BitVec.ofNat 64 len + BitVec.ofNat 64 g = BitVec.ofNat 64 (len+g) :=
    (BitVec.ofNat_add ..).symm
  have cl : BitVec.setWidth 32 (BitVec.ofNat 64 (L+1)) = BitVec.ofNat 32 (L+1) := by bv_omega
  have cd : BitVec.setWidth 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d := by bv_omega
  have succ : BitVec.setWidth 64 (BitVec.ofNat 32 (L+1)) = BitVec.ofNat 64 (L+1) := by bv_omega
  have eq : (BitVec.ofNat 32 (L+1) != BitVec.ofNat 32 d) = !decide (L+1=d) := by
    by_cases z : L+1=d
    · simp [z]
    · simp only [z,decide_false,Bool.not_false,bne_iff_ne,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have mask : BitVec.ofNat 64 hp &&& 63#64 = BitVec.ofNat 64 hp := by rw [show 63#64 = BitVec.ofNat 64 (2^6-1) from rfl,leaf_and64 hp 6 (by omega) (by decide),Nat.mod_eq_of_lt (by omega : hp < 2^6)]
  wp_sym_steps 6
  wp_sym_steps 5
  rw [tally]
  by_cases last : L+1=d
  · simp only [last,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
    wp_sym_steps 1
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm,last]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm] <;> bv_omega
    · simp [wp_norm]
    · refine ⟨fun j hj => ?_, trivial, ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]
  ·
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm,last]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm] <;> bv_omega
    · simp [wp_norm]
    · refine ⟨fun j hj => ?_, trivial, ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]

end Harness.Sha2.Sign32
