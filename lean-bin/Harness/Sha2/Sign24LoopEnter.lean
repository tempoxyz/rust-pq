import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Layers
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy24LayerTail
import Harness.Sha2.Vfy24LayerCall
import Harness.Shake.Sign16Layer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
def BitLanes : SepProp := (0x200260#64 ↦₆₄ᵣ 0x3830282018100800#64) ∗ (0x200268#64 ↦₆₄ᵣ 0xffffffffffffffff#64)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 40000000 in
theorem htStart (s : State) (P out fp : BitVec 64) (fl T i hp d : Nat)
    (hT : T < 2^64) (hi : i < 2^hp) (hp0 : 0 < hp) (hh : hp ≤ 9) (hd0 : 0 < d) (hd : d ≤ 22) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c0d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 T)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 fl)
    (x25 : s.readReg64 (.gpr 25#5) = fp)
    (x23 : s.readReg64 (.gpr 23#5) = out)
    (next : ∀ t : State, t.pc = 0x21c168#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      HTRegs t ([],[],T,i) hp d 0 1#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       Tables ∗
       BitLanes ∗
       ((s.sp + 32#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 48#64) ↦₆₄ P) ∗
       ((s.sp + 24#64) ↦₆₄ out) ∗
       ((s.sp + 120#64) ↦₆₄ fp) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 fl) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 192#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 200#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 208#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 216#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 224#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       ((s.sp + 240#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 268#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 616#64) ↦₆₄ 0#64) ∗
       ((s.sp + 624#64) ↦₆₄ 1#64) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       Tables ∗
       BitLanes ∗
       ((s.sp + 32#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 48#64) ↦₆₄ P) ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 268#64) 4 ∗
       memRegion (s.sp + 616#64) 8 ∗
       memRegion (s.sp + 624#64) 8 ∗
       memRegion (s.sp + 632#64) 8 ∗ F) post := by
  have hcode := sign24_hasCode
  have i32 : i < 2^32 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  have nz : BitVec.ofNat 32 d ≠ 0#32 := by bv_omega
  have mz : BitVec.ofNat 64 hp &&& 63#64 = BitVec.ofNat 64 hp := by
    rw [show 63#64 = BitVec.ofNat 64 (2^6-1) from rfl,Shake.Ht16.leaf_and64 hp 6 (by omega) (by decide),
      Nat.mod_eq_of_lt (by omega : hp < 2^6)]
  have iz : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by bv_omega
  have td : BitVec.truncate 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d := by bv_omega
  have ud : BitVec.setWidth 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d := by bv_omega
  have nz' : BitVec.ofNat 64 d ≠ 0#64 := by bv_omega
  have dz : BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := by bv_omega
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z632 => ?_
  refine SepWP.exists_elim fun z624 => ?_
  refine SepWP.exists_elim fun z616 => ?_
  refine SepWP.exists_elim fun z268 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  unfold Tables BitLanes
  wp_sym_steps 9
  wp_sym_steps 28
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Tables,BitLanes,BitVec.not_not,td,wp_norm]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [HTRegs,wp_norm,x21,x20] <;> bv_omega
  · simp [wp_norm]

end Harness.Sha2.Sign24
