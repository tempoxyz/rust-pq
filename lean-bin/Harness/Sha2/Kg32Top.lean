import Harness.Sha2.Kg32Ok
import Harness.Sha2.Xmss32Node
import Harness.Sha2.SeedCtx32Ok
import Harness.MemOpsProof
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Kg32Top
open Harness.Sha2.Kg32

/-- FIPS 205 key generation: all calls, including both musl primitives, are proved on the ELF. -/
theorem kg_ok : subroutine_ok Harness.Text.textProg 0x22a014#64 kgSpec := by
  have hms := Harness.MemOpsProof.memset_ok
  have hmc := Harness.MemOpsProof.memcpy_ok
  exact kg_main hmc (SeedCtx32.seed_ctx_ok hms hmc) (Xmss32.xmss_ok hms hmc)

/-- The bytes `kgSpec` writes to `sk` and `pk` are FIPS 205 `slh_keygen_internal`'s. -/
theorem kg_out_eq_spec (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (hl : p.lgw = 4)
    (skSeed skPrf pkSeed : List (BitVec 8)) (hsk : skSeed.length = 32) (hpk : pkSeed.length = 32)
    (hd1 : 1 ≤ p.d) (hd : p.d < 2 ^ 32) (hhp : p.hp ≤ 32) :
    (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp,
      pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp) =
      Spec.slhKeygenInternal p skSeed skPrf pkSeed :=
  kgS_eq_spec p hf hn hl skSeed skPrf pkSeed hsk hpk hd1 hd hhp

end Harness.Sha2.Kg32Top
