/-
Satisfiability witnesses for the lean-hw headline theorems (scope hw and hw-constructive in
scripts/lean-headline-theorems.txt), on top of the shared ones in SpecWitness. Built only in
lean-hw (lake build SpecWitnessHw); the theorems named here do not exist in lean/.

The theorems about the hardware paths take a hypothesis on Arm.haveSha2 or Arm.haveSha512, opaque
flags for whether the CPU has the instructions. No theorem can fix an opaque flag's value, so those
witnesses are stated over it (speclock_goal% T over% Arm.haveSha2: the hypotheses hold for some
value of the flag); config/lean-hw.json lists both flags as opaque_premises and speclock checks
they are opaque. The guard theorems (flag = false) need no witness here: speclock builds and
kernel-checks one itself.
-/
import SpecWitness
import Slhdsa.Proofs.ChainTop
import Slhdsa.Proofs.CompressTop
import Slhdsa.Proofs.Compress512Top

open Aeneas Aeneas.Std SpecWitness

theorem Witness.slhdsa.compress_spec : speclock_goal% slhdsa.compress_spec :=
  ⟨default, bz 64, 0#usize, by simp⟩

theorem Witness.slhdsa.S512.compress_spec : speclock_goal% slhdsa.S512.compress_spec :=
  ⟨default, bz 128, 0#usize, by simp⟩

theorem Witness.slhdsa.hw_compress512_spec : speclock_goal% slhdsa.hw_compress512_spec :=
  ⟨default, bz 128, 0#usize, by simp⟩

theorem Witness.slhdsa.chain_blocks_spec : speclock_goal% slhdsa.chain_blocks_spec :=
  ⟨0#usize, by simp, default, Slice.new _, Slice.new _, Slice.new _, by simp, by simp⟩

theorem Witness.slhdsa.hw_chain_all_spec : speclock_goal% slhdsa.hw_chain_all_spec over% Arm.haveSha2 :=
  ⟨true, rfl, 16#usize, Or.inl (by simp), default, Slice.new _, Slice.new _, Slice.new _, by simp, by simp⟩

theorem Witness.slhdsa.hw_compress_block_spec : speclock_goal% slhdsa.hw_compress_block_spec over% Arm.haveSha2 :=
  ⟨true, rfl⟩

theorem Witness.slhdsa.hw_compress_block512_spec : speclock_goal% slhdsa.hw_compress_block512_spec over% Arm.haveSha512 :=
  ⟨true, rfl⟩

theorem Witness.slhdsa.compress_block_undef : speclock_goal% slhdsa.compress_block_undef over% Arm.haveSha2 :=
  ⟨false, rfl⟩

theorem Witness.slhdsa.compress_block_no_spec : speclock_goal% slhdsa.compress_block_no_spec over% Arm.haveSha2 :=
  ⟨false, rfl⟩

theorem Witness.slhdsa.chain_all_undef : speclock_goal% slhdsa.chain_all_undef over% Arm.haveSha2 :=
  ⟨false, rfl⟩

theorem Witness.slhdsa.chain_all_no_spec : speclock_goal% slhdsa.chain_all_no_spec over% Arm.haveSha2 :=
  ⟨false, rfl⟩

theorem Witness.slhdsa.compress_block512_undef : speclock_goal% slhdsa.compress_block512_undef over% Arm.haveSha512 :=
  ⟨false, rfl⟩

theorem Witness.slhdsa.compress_block512_no_spec : speclock_goal% slhdsa.compress_block512_no_spec over% Arm.haveSha512 :=
  ⟨false, rfl⟩
