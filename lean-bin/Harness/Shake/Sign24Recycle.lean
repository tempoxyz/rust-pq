/- Recycle the FORS scratch slots. The returned signature bytes remain disjoint from all future writes. -/
import Harness.Shake.Sign24Bridge
import Harness.Shake.Sign24FGo
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

def Spare (sp : BitVec 64) : SepProp :=
  memRegion (sp + 24#64) 8 ∗
  memRegion (sp + 32#64) 8 ∗
  memRegion (sp + 360#64) 8 ∗
  memRegion (sp + 368#64) 8 ∗
  memRegion (sp + 376#64) 8 ∗
  memRegion (sp + 336#64) 24 ∗
  memRegion (sp + 384#64) 24 ∗
  memRegion (sp + 108#64) 4 ∗
  memRegion (sp + 680#64) 176 ∗
  memRegion (sp + 432#64) 4 ∗
  memRegion (sp + 468#64) 4 ∗
  memRegion (sp + 472#64) 176

def Used (sp : BitVec 64) (t leaf hp : Nat) (dp fp : BitVec 64) (cap off0 off : Nat)
    (fs : List (BitVec 8)) : SepProp :=
  ((sp + 40#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
  ((sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
  memRegion (sp + 648#64) 32 ∗ VMo (sp + 856#64) off0 cap fp off fs ∗
  ((sp + 872#64) ↦₆₄ BitVec.ofNat 64 fs.length) ∗ memRegion (sp + 408#64) 24 ∗
  ((sp + 80#64) ↦₆₄ (BitVec.ofNat 64 t)) ∗ ((sp + 104#64) ↦₃₂ (BitVec.ofNat 32 leaf)) ∗
  At (sp + 440#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗ ((sp + 88#64) ↦₆₄ dp) ∗ Spare sp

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
  sep_frame_apply entails_frame_left (Xmss16.at_mem (sp + 440#64) (BitVec.ofNat 64 t) 0#32 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32)
  sep_frame_apply entails_frame_left (pointsTo32_entails_memRegion (sp + 104#64) (BitVec.ofNat 32 leaf))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 88#64) dp)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 80#64) (BitVec.ofNat 64 t))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 856#64) (BitVec.ofNat 64 cap))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 864#64) fp)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (sp + 872#64) (BitVec.ofNat 64 fs.length))
  refine Entails.of_eq ?_
  unfold Staging InitSlots Spare Waste
  rw [memRegion_split' (b := sp + 104#64) (N := 8) (n := 4) (k := 4) (b' := sp + 108#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 648#64) (N := 208) (n := 32) (k := 176) (b' := sp + 680#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 408#64) (N := 28) (n := 24) (k := 4) (b' := sp + 432#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 440#64) (N := 208) (n := 28) (k := 180) (b' := sp + 468#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 468#64) (N := 180) (n := 4) (k := 176) (b' := sp + 472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 856#64) (N := 24) (n := 8) (k := 16) (b' := sp + 864#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 864#64) (N := 16) (n := 8) (k := 8) (b' := sp + 872#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [HeapAt, BitVec.add_assoc, BitVec.reduceAdd]
  frame_perm

end Harness.Shake.Sign24
