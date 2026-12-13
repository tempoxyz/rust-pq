import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentPad
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

theorem splitMessage (s : State) (d : Args) (j i : Nat) (g : Good d 16)
    (hj : j < d.a) (hi : i < d.k) :
    ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ msg d j i) =
      ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ (addr d j i).compress) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) ↦ₛ lhs d j i) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) ↦ₛ rhs d j i) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64) ↦ₛ ([0x80#8] ++ List.replicate 7 0#8 ++ [0x03#8,0xb0#8])) := by
  obtain ⟨hl,hr⟩ := lenPair g hj i hi
  simp only [msg,pairBlk,List.append_assoc]
  rw [pointsToBytes_append,pointsToBytes_append,pointsToBytes_append,
    adrs_compress_length,hl,hr]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
set_option maxHeartbeats 26000000 in
theorem one (s : State) (d : Args) (hmc : MemcpyOk) (j i : Nat)
    (g : Good d 16) (hj : j < d.a) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216dc8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (tree : BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree) (r : Lane s d j i)
    (next : ∀ t : State, t.pc = (if (i+1) = d.k then 0x216f30#64 else 0x216dc8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j (i+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i (j+1))) ∗
       ((s.sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i (j+1) + 1)) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ msg d j i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j + 1)) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*i)) 64 ∗ F) post := by
  have sliced := pointsToBytes_focus d.sigp d.sig (d.start 16 i+16+16*j) 16
    (auth_range d i j g hi hj (by decide))
  rw [← auth] at sliced
  rw [sliced,memRegion_split' (b := (s.sp + 544#64 + BitVec.ofNat 64 (64*i))) (N := 64) (n := 22) (k := 42)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64)) (N := 42) (n := 16) (k := 26)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64)) (N := 26) (n := 16) (k := 10)
      (b' := ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64)) rfl (by rw [BitVec.add_assoc (s.sp + 544#64 + BitVec.ofNat 64 (64*i))]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (pair s d hmc j i g hj hi
    (((s.sp + 2924#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j + 1)) ∗
       memRegion ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 54#64) 10 ∗
       (d.sigp ↦ₛ (d.sig.take (d.start 16 i+16+16*j))) ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j+16)) ↦ₛ (d.sig.drop (d.start 16 i+16+16*j+16))) ∗
       F) target post hpc hrun hal tree r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (pad u d j i g hi
    (Pad s.sp d j ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) ↦ₛ auth d i j) ∗
       ((s.sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i j) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ (addr d j i).compress) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) ↦ₛ lhs d j i) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 38#64) ↦ₛ rhs d j i) ∗
       (d.sigp ↦ₛ (d.sig.take (d.start 16 i+16+16*j))) ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j+16)) ↦ₛ (d.sig.drop (d.start 16 i+16+16*j+16))) ∗
       F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt (ct.trans cu))
  rw [splitMessage s d j i g hj hi,sliced];frame_perm

end Path

end Harness.Sha2.Fpk16
