import Harness.Sha2.Sha256FromBase
import Harness.Sha2.Sha512FromBase
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Kg24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/-- SHA-2 caches both compression states after a full block of zero-padded PK.seed.
The 120-byte Rust layout has the SHA-256 state at +64 and PK.seed at +96. -/
def seedSt (seed : List (BitVec 8)) : List (BitVec 32) :=
  Spec.SHA256.compress Spec.SHA256.H0 (seed ++ List.replicate 40 0#8)

def seedSt512 (seed : List (BitVec 8)) : List (BitVec 64) :=
  Spec.SHA512.compress Spec.SHA512.H0 (seed ++ List.replicate 104 0#8)

def seedBytes (seed : List (BitVec 8)) : List (BitVec 8) :=
  C512.enc64 (seedSt512 seed) ++ enc32 (seedSt seed) ++ seed

@[simp] theorem seedSt_length (seed : List (BitVec 8)) : (seedSt seed).length = 8 :=
  SF256.compress_length _ _

@[simp] theorem seedSt512_length (seed : List (BitVec 8)) : (seedSt512 seed).length = 8 :=
  SF.compress_length _ _

theorem seedBytes_length (seed : List (BitVec 8)) (h : seed.length = 24) :
    (seedBytes seed).length = 120 := by simp [seedBytes,h]

end Harness.Sha2.Kg24

namespace Harness.Sha2.SeedCtx24
open Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude

abbrev Tables : SepProp := KTab ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0)

def seedCtxSpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) where
  pre := fun (out, pk, seed) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = pk ∧ seed.length = 24⌝ ∗
    memRegion out 120 ∗ (pk ↦ₛ seed) ∗ Tables ∗ stackFrameAt s0.sp 1936
  post := fun (out, pk, seed) s0 _ =>
    (out ↦ₛ seedBytes seed) ∗ (pk ↦ₛ seed) ∗ Tables ∗ stackFrameAt s0.sp 1936

def SeedCtxOk : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x21d8e4#64 seedCtxSpec

end Harness.Sha2.SeedCtx24
