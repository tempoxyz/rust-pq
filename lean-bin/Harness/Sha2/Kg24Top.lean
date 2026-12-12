import Harness.Sha2.Kg24Ok
import Harness.Sha2.Xmss24Node
import Harness.Sha2.SeedCtx24Ok
import Harness.MemOpsProof
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Kg24Top
open Harness.Sha2.Kg24

/-- FIPS 205 key generation: all calls, including both musl primitives, are proved on the ELF. -/
theorem kg_ok : subroutine_ok Harness.Text.textProg 0x229f3c#64 kgSpec := by
  have hms := Harness.MemOpsProof.memset_ok
  have hmc := Harness.MemOpsProof.memcpy_ok
  exact kg_main hmc (SeedCtx24.seed_ctx_ok hms hmc) (Xmss24.xmss_ok hms hmc)

/-- The bytes `kgSpec` writes to `sk` and `pk` are FIPS 205 `slh_keygen_internal`'s. -/
theorem kg_out_eq_spec (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24) (hl : p.lgw = 4)
    (skSeed skPrf pkSeed : List (BitVec 8)) (hsk : skSeed.length = 24) (hpk : pkSeed.length = 24)
    (hd1 : 1 ≤ p.d) (hd : p.d < 2 ^ 32) (hhp : p.hp ≤ 32) :
    (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp,
      pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp) =
      Spec.slhKeygenInternal p skSeed skPrf pkSeed :=
  kgS_eq_spec p hf hn hl skSeed skPrf pkSeed hsk hpk hd1 hd hhp

end Harness.Sha2.Kg24Top
