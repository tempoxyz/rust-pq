/- Recycle the FORS scratch slots. The returned signature bytes remain disjoint from all future writes. -/
import Harness.Shake.Sign32Bridge
import Harness.Shake.Sign32FGo
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

def Spare (sp : BitVec 64) : SepProp :=
  memRegion (sp + 24#64) 8 ∗
  memRegion (sp + 32#64) 8 ∗
  memRegion (sp + 40#64) 8 ∗
  memRegion (sp + 48#64) 8 ∗
  memRegion (sp + 424#64) 8 ∗
  memRegion (sp + 432#64) 8 ∗
  memRegion (sp + 440#64) 8 ∗
  memRegion (sp + 400#64) 24 ∗
  memRegion (sp + 448#64) 32 ∗
  memRegion (sp + 124#64) 4 ∗
  memRegion (sp + 752#64) 176 ∗
  memRegion (sp + 504#64) 4 ∗
  memRegion (sp + 544#64) 176 ∗
  memRegion (sp + 956#64) 4

def Used (sp : BitVec 64) (t leaf hp : Nat) (dp fp : BitVec 64) (cap off0 off : Nat)
    (fs : List (BitVec 8)) : SepProp :=
  ((sp + 72#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
  ((sp + 80#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
  memRegion (sp + 720#64) 32 ∗ VMo (sp + 480#64) off0 cap fp off fs ∗
  ((sp + 496#64) ↦₆₄ BitVec.ofNat 64 fs.length) ∗ memRegion (sp + 512#64) 32 ∗
  ((sp + 96#64) ↦₆₄ (BitVec.ofNat 64 t)) ∗ ((sp + 120#64) ↦₃₂ (BitVec.ofNat 32 leaf)) ∗
  At (sp + 928#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗ ((sp + 104#64) ↦₆₄ dp) ∗ Spare sp

def Waste (fp : BitVec 64) (cap off0 off : Nat) (fs : List (BitVec 8)) : SepProp :=
  memRegion (fp + BitVec.ofNat 64 fs.length) (cap - fs.length) ∗
  memRegion (newPtr1 off0) (off - off0 - cap)

set_option maxHeartbeats 16000000 in
theorem recycle (sp : BitVec 64) (t leaf hp : Nat) (dp fp : BitVec 64) (cap off0 off : Nat)
    (fs : List (BitVec 8)) :
    Used sp t leaf hp dp fp cap off0 off fs ⊢
      Staging sp hp ∗ (fp ↦ₛ fs) ∗ HeapAt off ∗ Waste fp cap off0 off fs := by
  unfold Used VMo
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame_apply entails_frame_left (Xmss16.at_mem (sp + 928#64) (BitVec.ofNat 64 t) 0#32 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32)
  sep_frame_apply entails_frame_left (pointsTo32_entails_memRegion (sp + 120#64) (BitVec.ofNat 32 leaf))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 104#64) dp)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 96#64) (BitVec.ofNat 64 t))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 480#64) (BitVec.ofNat 64 cap))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 488#64) fp)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 496#64) (BitVec.ofNat 64 fs.length))
  refine Entails.of_eq ?_
  unfold Staging InitSlots Spare Waste
  rw [memRegion_split' (b := sp + 120#64) (N := 8) (n := 4) (k := 4) (b' := sp + 124#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 720#64) (N := 208) (n := 32) (k := 176) (b' := sp + 752#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 480#64) (N := 28) (n := 8) (k := 20) (b' := sp + 488#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 488#64) (N := 20) (n := 8) (k := 12) (b' := sp + 496#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 496#64) (N := 12) (n := 8) (k := 4) (b' := sp + 504#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 512#64) (N := 208) (n := 32) (k := 176) (b' := sp + 544#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 928#64) (N := 32) (n := 28) (k := 4) (b' := sp + 956#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [HeapAt, BitVec.add_assoc, BitVec.reduceAdd]
  frame_perm

end Harness.Shake.Sign32
