import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32SeedCopy
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy32Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Sha2.Vfy32 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
theorem prepareForest (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (p : Spec.Params) (v : Profile p) (P out md : BitVec 64) (dg : List (BitVec 8)) (pk : List (BitVec 8)) (hpk : pk.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223288#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (p.h-p.hp))
    (x9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((Spec.toInt ((dg.drop p.mdBytes).take p.treeBytes) % 2^64)))
    (x11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((Spec.toInt ((dg.drop (p.mdBytes+p.treeBytes)).take p.leafBytes) % 2^64)))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 p.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 p.k)
    (x29 : s.readReg64 (.gpr 29#5) = md)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.mdBytes)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.hp)
    (x23 : s.readReg64 (.gpr 23#5) = P)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (next : ∀ (t : State) (pad : BitVec 32) (J : SepProp), t.pc = 0x2236e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (Shake.Vfy16.leafB p dg) →
      t.readReg64 (.gpr 23#5) = P →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 p.k →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 p.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.mdBytes →
      t.readReg64 (.gpr 29#5) = md →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (Shake.Vfy16.treeB p dg) →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.hp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 (Shake.Vfy16.treeB p dg)) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ BitVec.ofNat 32 (Shake.Vfy16.leafB p dg)) ∗
       ((s.sp + 560#64) ↦₆₄ BitVec.ofNat 64 (Shake.Vfy16.treeB p dg)) ∗
       ((s.sp + 568#64) ↦₃₂ 0#32) ∗
       ((s.sp + 572#64) ↦₃₂ 3#32) ∗
       ((s.sp + 576#64) ↦₃₂ BitVec.ofNat 32 (Shake.Vfy16.leafB p dg)) ∗
       ((s.sp + 616#64) ↦₆₄ 0#64) ∗
       ((s.sp + 624#64) ↦₆₄ 4#64) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗
       ((s.sp + 40#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^p.hp-1))) ∗
       ((s.sp + 48#64) ↦₆₄ out) ∗
       ((s.sp + 364#64) ↦₃₂ 0#32) ∗
       ((s.sp + 580#64) ↦₃₂ 0#32) ∗
       ((s.sp + 368#64) ↦₆₄ (pad ++ 0#32)) ∗
       ((s.sp + 584#64) ↦₆₄ (pad ++ 0#32)) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg32.IV ∗
       Work s.sp ∗
       J ∗
       Shake.Sign16.TypS ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 4 ∗
       memRegion (s.sp + 364#64) 4 ∗
       memRegion (s.sp + 368#64) 4 ∗
       memRegion (s.sp + 372#64) 4 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 8 ∗
       memRegion (s.sp + 576#64) 8 ∗
       memRegion (s.sp + 584#64) 8 ∗
       memRegion (s.sp + 616#64) 8 ∗
       memRegion (s.sp + 624#64) 8 ∗
       memRegion (s.sp + 632#64) 8 ∗
       memRegion (s.sp + 376#64) 128 ∗
       (0x1244682#64 ↦ₛ pk) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg32.IV ∗
       Work s.sp ∗
       Shake.Sign16.TypS ∗ F) post := by
  have htree := v.valid.tree_le
  have two : 2*p.hp ≤ p.h := by rw [v.valid.h_eq];exact Nat.mul_le_mul_right _ v.valid.d_ge
  have pos := v.valid.hp_pos
  refine Harness.Sha2.Sched.pre_eq ?_ (writeAddress s (Spec.toInt ((dg.drop p.mdBytes).take p.treeBytes) % 2^64) (Spec.toInt ((dg.drop (p.mdBytes+p.treeBytes)).take p.leafBytes) % 2^64) p.hp (p.h-p.hp)
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _)) v.valid.hp_le (by omega) htree
    (memRegion (s.sp + 372#64) 4 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 8 ∗
       memRegion (s.sp + 576#64) 8 ∗
       memRegion (s.sp + 584#64) 8 ∗
       memRegion (s.sp + 616#64) 8 ∗
       memRegion (s.sp + 624#64) 8 ∗
       memRegion (s.sp + 632#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 376#64) 128 ∗
       (0x1244682#64 ↦ₛ pk) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg32.IV ∗
       Work s.sp ∗ F) target post hpc hrun hal x8 x9 x11 x20 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u21 u19 u24 ku
  change u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ((Shake.Vfy16.treeB p dg)) at u21
  refine Harness.Sha2.Sched.pre_eq ?_ (initSeed hms hmc u pk hpk (((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 (Shake.Vfy16.treeB p dg)) ∗
       ((s.sp + 352#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 360#64) ↦₃₂ BitVec.ofNat 32 (Shake.Vfy16.leafB p dg)) ∗
       ((s.sp + 364#64) ↦₃₂ 0#32) ∗
       ((s.sp + 368#64) ↦₃₂ 0#32) ∗
       memRegion (s.sp + 372#64) 4 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 8 ∗
       memRegion (s.sp + 576#64) 8 ∗
       memRegion (s.sp + 584#64) 8 ∗
       memRegion (s.sp + 616#64) 8 ∗
       memRegion (s.sp + 624#64) 8 ∗
       memRegion (s.sp + 632#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       Shake.Sign16.TypS ∗ F)
    target post up ur ua ul (by rw [us];exact u0) u1 ?_)
  · rw [us];unfold Shake.Vfy16.treeB Shake.Vfy16.leafB;frame_perm
  intro w0 J wp0 wr wa ws kv
  refine Harness.Sha2.Sched.pre_eq ?_ (copyView w0 (Shake.Vfy16.treeB p dg) (Shake.Vfy16.leafB p dg) p.hp p.k out v.k v.valid.k_le
    (((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg32.IV ∗
       Work s.sp ∗
       J ∗
       Shake.Sign16.TypS ∗ F) target post wp0 wr wa (((kv.1 26#5 (by decide)).trans (ku.1 26#5 (by decide))).trans x26) ((kv.1 24#5 (by decide)).trans u24) (((kv.1 22#5 (by decide)).trans (ku.1 22#5 (by decide))).trans x22) ?_)
  · rw [ws,us];frame_perm
  intro t pad tp tr ta ts kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t pad J tp tr ta (ts.trans (ws.trans us))
    ((kt.1 19#5 (by decide)).trans ((kv.1 19#5 (by decide)).trans u19)) ((((kt.1 23#5 (by decide)).trans (kv.1 23#5 (by decide))).trans (ku.1 23#5 (by decide))).trans x23) ((((kt.1 26#5 (by decide)).trans (kv.1 26#5 (by decide))).trans (ku.1 26#5 (by decide))).trans x26) ((((kt.1 27#5 (by decide)).trans (kv.1 27#5 (by decide))).trans (ku.1 27#5 (by decide))).trans x27) ((((kt.1 28#5 (by decide)).trans (kv.1 28#5 (by decide))).trans (ku.1 28#5 (by decide))).trans x28) ((((kt.1 29#5 (by decide)).trans (kv.1 29#5 (by decide))).trans (ku.1 29#5 (by decide))).trans x29) ((kt.1 21#5 (by decide)).trans ((kv.1 21#5 (by decide)).trans u21)) ((((kt.1 20#5 (by decide)).trans (kv.1 20#5 (by decide))).trans (ku.1 20#5 (by decide))).trans x20)
    (kt.2.2.trans (kv.2.2.trans ku.2.2)))
  rw [ws,us] <;> frame_perm

end Harness.Sha2.Sign32
