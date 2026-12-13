import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Store
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem digestThen (v r : Spec.SHA256.State) (blk : List (BitVec 8)) (hr : r = rounds (Spec.SHA256.schedule blk) (D.addIV v) 64) :
    (((SF256.digest (Spec.SHA256.compress [(v.1 + 0x6a09e667#32), (v.2.1 + 0xbb67ae85#32), (v.2.2.1 + 0x3c6ef372#32), (v.2.2.2.1 + 0xa54ff53a#32), (v.2.2.2.2.1 + 0x510e527f#32), (v.2.2.2.2.2.1 + 0x9b05688c#32), (v.2.2.2.2.2.2.1 + 0x1f83d9ab#32), (v.2.2.2.2.2.2.2 + 0x5be0cd19#32)] blk))).take 16) =
      [(r.1 + (D.addIV v).1).extractLsb' 24 8, (r.1 + (D.addIV v).1).extractLsb' 16 8, (r.1 + (D.addIV v).1).extractLsb' 8 8, (r.1 + (D.addIV v).1).extractLsb' 0 8, (r.2.1 + (D.addIV v).2.1).extractLsb' 24 8, (r.2.1 + (D.addIV v).2.1).extractLsb' 16 8, (r.2.1 + (D.addIV v).2.1).extractLsb' 8 8, (r.2.1 + (D.addIV v).2.1).extractLsb' 0 8, (r.2.2.1 + (D.addIV v).2.2.1).extractLsb' 24 8, (r.2.2.1 + (D.addIV v).2.2.1).extractLsb' 16 8, (r.2.2.1 + (D.addIV v).2.2.1).extractLsb' 8 8, (r.2.2.1 + (D.addIV v).2.2.1).extractLsb' 0 8, (r.2.2.2.1 + (D.addIV v).2.2.2.1).extractLsb' 24 8, (r.2.2.2.1 + (D.addIV v).2.2.2.1).extractLsb' 16 8, (r.2.2.2.1 + (D.addIV v).2.2.2.1).extractLsb' 8 8, (r.2.2.2.1 + (D.addIV v).2.2.2.1).extractLsb' 0 8] := by
  rw [SF256.compress_eq _ _ _ _ _ _ _ _ _ r hr.symm, SF256.digest8]
  rfl

set_option maxHeartbeats 12000000 in
theorem emit (s : State) (out : BitVec 64) (din : List (BitVec 8)) (v : Spec.SHA256.State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215b04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 752#64))
    (x8 : s.readReg64 (.gpr 8#5) = 48#64)
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 v.1)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 v.2.1)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.2.1)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 v.2.2.2.1)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 v.2.2.2.2.1)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 v.2.2.2.2.2.1)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.1)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.2)
    (next : ∀ t : State, t.pc = 0x215ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 144#64) ↦ₛ din) ∗
       memRegion (s.sp + 688#64) 256 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (out ↦ₛ (((SF256.digest (Spec.SHA256.compress [(v.1 + 0x6a09e667#32), (v.2.1 + 0xbb67ae85#32), (v.2.2.1 + 0x3c6ef372#32), (v.2.2.2.1 + 0xa54ff53a#32), (v.2.2.2.2.1 + 0x510e527f#32), (v.2.2.2.2.2.1 + 0x9b05688c#32), (v.2.2.2.2.2.2.1 + 0x1f83d9ab#32), (v.2.2.2.2.2.2.2 + 0x5be0cd19#32)] (lastBlock din)))).take 16)) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 144#64) ↦ₛ din) ∗
       cellsO (s.sp + 688#64) 0 (arr (Spec.SHA256.blockWords (lastBlock din)) 0) ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       memRegion out 16 ∗
       KTab ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (D.compute s (lastBlock din) v
    (((s.sp + 144#64) ↦ₛ din) ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       memRegion out 16 ∗ F) target post hpc hrun hal x20 x8 x22 x29 x28 x25 x26 x23 x27 x24 x21 ?_)
  · frame_perm
  intro u r up ur ua us hr rr u0 _ u13 u11 u9 u8 cu
  obtain ⟨u3,_,u12,u10,_⟩ := rr
  refine Harness.Sha2.Sched.pre_eq ?_ (writeLast u out (D.addIV v) r (((s.sp + 144#64) ↦ₛ din) ∗
       memRegion (s.sp + 688#64) 256 ∗
       KTab ∗ F)
    target post up ur ua u3 u0 u12 u10 u13 u11 u9 u8 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts ct
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts (ct.trans cu))
  rw [digestThen v r _ hr]
  frame_perm

end Harness.Sha2.PrfMsg16
