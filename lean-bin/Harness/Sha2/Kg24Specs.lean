/-
Contracts of the SHA2 `n = 24` key-generation routines above the hash primitives:
sk_blocks (0x21f2fc), wots_pk_gen (0x221564), xmss_node_with::<Sha2, 24> (0x2200cc) and
slh_keygen_internal_with::<Sha2, 24> (0x229f3c), with the .rodata they read and the stack each
uses below its entry sp.
-/
import Harness.Sha2.Kg24Ref
import Harness.Sha2.ThashVals16Base
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Kg24
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- The start/end tables passed to chain_blocks_portable: 67 zeros at 0x2002f0, 67 fifteens at
0x2003fc, 67 ones at 0x200508. -/
abbrev Zeros : SepProp := 0x2002f0#64 ↦ᵣ enc32 zerosL
abbrev Fifteens : SepProp := 0x2003fc#64 ↦ᵣ enc32 fifteensL
abbrev Ones : SepProp := 0x200508#64 ↦ᵣ enc32 onesL

/-- Everything wots_pk_gen and its callees read from .rodata. -/
abbrev RoW : SepProp :=
  KTab ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ Harness.Adrs.Tables ∗ ThashVals16.Tab2 ∗ Zeros ∗ Fifteens ∗ Ones

/-- Everything xmss_node and its callees read from .rodata. -/
abbrev RoX : SepProp := RoW

/-- sk_blocks uses 4496 bytes, chain_blocks_portable 800 under it. -/
abbrev skbFrame : Nat := 4496 + 800

/-- wots_pk_gen uses 4368 bytes; sk_blocks is its deepest callee. -/
abbrev wotsFrame : Nat := 4368 + skbFrame

/-- xmss_node at height z uses 288 bytes a level above wots_pk_gen's. -/
abbrev xFrame (z : Nat) : Nat := 288 * (z + 1) + wotsFrame

/-- sk_blocks(out, sk_seed, seed, adrs): the 67 blocks at out (4288 bytes) get the 51 PRF
outputs, in F's short blocks under the caller's type, then 16 zero blocks. -/
def skbSpec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 32) × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  pre := fun (out, skp, seed, a, sk, st, layer, tree, typ, kp, w2, w3) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = skp ∧
      s0.readReg64 (.gpr 2#5) = seed ∧ s0.readReg64 (.gpr 3#5) = a ∧
      sk.length = 24 ∧ st.length = 8⌝ ∗
    memRegion out 4288 ∗ (skp ↦ₛ sk) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗
    Ad a layer tree typ kp w2 w3 ∗ KTab ∗ Harness.Adrs.Tables ∗ Zeros ∗ Ones ∗
    stackFrameAt s0.sp skbFrame
  post := fun (out, skp, seed, a, sk, st, layer, tree, typ, kp, w2, w3) s0 _ =>
    (out ↦ₛ (skRes st layer tree typ kp sk ++ List.replicate 1024 0#8)) ∗ (skp ↦ₛ sk) ∗
    ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad a layer tree typ kp w2 w3 ∗ KTab ∗ Harness.Adrs.Tables ∗
    Zeros ∗ Ones ∗ stackFrameAt s0.sp skbFrame

/-- wots_pk_gen(out, sk_seed, seed, adrs): the WOTS+ public key of key pair kp. -/
def wotsSpec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  pre := fun (out, skp, seed, a, sk, pk, layer, tree, typ, kp, w2, w3) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = skp ∧
      s0.readReg64 (.gpr 2#5) = seed ∧ s0.readReg64 (.gpr 3#5) = a ∧ sk.length = 24⌝ ∗
    memRegion out 24 ∗ (skp ↦ₛ sk) ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
    Ad a layer tree typ kp w2 w3 ∗ RoW ∗ stackFrameAt s0.sp wotsFrame
  post := fun (out, skp, seed, a, sk, pk, layer, tree, typ, kp, w2, w3) s0 _ =>
    (out ↦ₛ wotsS pk sk layer tree typ kp) ∗ (skp ↦ₛ sk) ∗
    (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ Ad a layer tree typ kp w2 w3 ∗ RoW ∗
    stackFrameAt s0.sp wotsFrame

/-- xmss_node(out, sk_seed, i, z, seed, tree, layer) at height z. -/
def xmssSpec (z : Nat) : Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32) where
  pre := fun (out, skp, seed, sk, pk, layer, tree, i) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = skp ∧
      (s0.readReg64 (.gpr 2#5)).truncate 32 = i ∧
      (s0.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z ∧
      s0.readReg64 (.gpr 4#5) = seed ∧ s0.readReg64 (.gpr 5#5) = tree ∧
      (s0.readReg64 (.gpr 6#5)).truncate 32 = layer ∧ sk.length = 24 ∧ z < 32⌝ ∗
    memRegion out 24 ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (skp ↦ₛ sk) ∗ RoX ∗
    stackFrameAt s0.sp (xFrame z)
  post := fun (out, skp, seed, sk, pk, layer, tree, i) s0 _ =>
    (out ↦ₛ xmssS pk sk layer tree z i) ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
    (skp ↦ₛ sk) ∗ RoX ∗ stackFrameAt s0.sp (xFrame z)

/-- slh_keygen_internal(d, h', sk_seed, sk, pk): SK.prf and PK.seed are the globals at
0x124465a and 0x1244672. -/
def kgSpec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × Nat) where
  pre := fun (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp) s0 =>
    ⌜(s0.readReg64 (.gpr 0#5)).truncate 32 = d ∧
      (s0.readReg64 (.gpr 1#5)).truncate 32 = BitVec.ofNat 32 hp ∧
      s0.readReg64 (.gpr 2#5) = skp ∧ s0.readReg64 (.gpr 3#5) = sko ∧
      s0.readReg64 (.gpr 4#5) = pko ∧ skSeed.length = 24 ∧ skPrf.length = 24 ∧
      pkSeed.length = 24 ∧ hp < 32⌝ ∗
    memRegion sko 96 ∗ memRegion pko 48 ∗ (skp ↦ₛ skSeed) ∗ (0x124465a#64 ↦ₛ skPrf) ∗
    (0x1244672#64 ↦ₛ pkSeed) ∗ RoX ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗ stackFrameAt s0.sp (208 + xFrame hp)
  post := fun (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp) s0 _ =>
    (sko ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed d hp)) ∗
    (pko ↦ₛ (pkSeed ++ kgRoot skSeed pkSeed d hp)) ∗ (skp ↦ₛ skSeed) ∗
    (0x124465a#64 ↦ₛ skPrf) ∗ (0x1244672#64 ↦ₛ pkSeed) ∗ RoX ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗
    stackFrameAt s0.sp (208 + xFrame hp)

end Harness.Sha2.Kg24
