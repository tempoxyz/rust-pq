import KeccakBin
import Harness

-- Standalone keccak-driver.elf binary proof
#print axioms KeccakBin.Code.permuteCode_eq_elf
#print axioms KeccakBin.Data.rcTable_eq_elf
#print axioms KeccakBin.Proof.permute_ok
#print axioms KeccakBin.SpecLink.keccakF_eq_spec

-- Harness ELF text, musl memory ops, Keccak permute, SHAKE256 sponge
#print axioms Harness.Text.textCode_eq_elf
#print axioms Harness.Text.textProg_hasWords
#print axioms Harness.MemOpsProof.memset_ok
#print axioms Harness.MemOpsProof.memcpy_ok
#print axioms Harness.MemOpsProof.memcmp_ok
#print axioms Harness.Permute.Proof.permute_ok
#print axioms Harness.Permute.Proof.keccakF_spec
#print axioms Harness.Sponge.Finish.finish_ok
#print axioms Harness.Sponge.finishRef_eq_spec
#print axioms Harness.Sponge.shake256_eq

-- SHAKE SLH-DSA subroutines (all 6 keygen, all 6 verify, 128s/128f sign)
#print axioms Harness.Shake.Kg16.kg16_ok
#print axioms Harness.Shake.Kg16.kg16_eq_spec
#print axioms Harness.Shake.Kg24.kg24_ok
#print axioms Harness.Shake.Kg24.kg24_eq_spec
#print axioms Harness.Shake.Kg32.kg32_ok
#print axioms Harness.Shake.Kg32.kg32_eq_spec
#print axioms Harness.Shake.Vfy16.vfy16_ok
#print axioms Harness.Shake.Vfy24.vfy24_ok
#print axioms Harness.Shake.Vfy32.vfy32_ok
#print axioms Harness.Shake.Sign16.sign16_ok
#print axioms Harness.Shake.Sign16.sign16_ok_128s
#print axioms Harness.Shake.Sign16.sign16_ok_128f
#print axioms Harness.Shake.Sign24.sign24_ok
#print axioms Harness.Shake.Sign24.sign24_ok_192s
#print axioms Harness.Shake.Sign24.sign24_ok_192f
#print axioms Harness.Shake.Sign32.sign32_ok
#print axioms Harness.Shake.Sign32.sign32_ok_256s
#print axioms Harness.Shake.Sign32.sign32_ok_256f

-- SHA-2 primitives and keygen at all three output widths
#print axioms Harness.Sha2.Sched.sched_ok
#print axioms Harness.Sha2.SF256.sha256_from_ok
#print axioms Harness.Sha2.C512.c512_ok
#print axioms Harness.Sha2.SF.sf_ok
#print axioms Harness.Sha2.Mgf.mgf1_ok
#print axioms Harness.Sha2.Kg16Top.kg_ok
#print axioms Harness.Sha2.Kg16Top.kg_out_eq_spec
#print axioms Harness.Sha2.SeedCtx24.seed_ctx_ok
#print axioms Harness.Sha2.Chain24.chain_with
#print axioms Harness.Sha2.SkBlocks24.skb_ok
#print axioms Harness.Sha2.ThashVals24.thash_vals_ok
#print axioms Harness.Sha2.Wots24.wots_ok
#print axioms Harness.Sha2.Xmss24.xmss_ok
#print axioms Harness.Sha2.Kg24Top.kg_ok
#print axioms Harness.Sha2.Kg24Top.kg_out_eq_spec
#print axioms Harness.Sha2.SeedCtx32.seed_ctx_ok
#print axioms Harness.Sha2.Chain32.chain_with
#print axioms Harness.Sha2.SkBlocks32.skb_ok
#print axioms Harness.Sha2.ThashVals32.thash_vals_ok
#print axioms Harness.Sha2.Wots32.wots_ok
#print axioms Harness.Sha2.Xmss32.xmss_ok
#print axioms Harness.Sha2.Kg32Top.kg_ok
#print axioms Harness.Sha2.Kg32Top.kg_out_eq_spec
#print axioms Harness.Sha2.Fpk16.fpk16_ok
#print axioms Harness.Sha2.Fpk16.reference
#print axioms Harness.Sha2.Fpk24.fpk24_ok
#print axioms Harness.Sha2.Fpk24.reference
#print axioms Harness.Sha2.Fpk32.fpk32_ok
#print axioms Harness.Sha2.Fpk32.reference
#print axioms Harness.Sha2.Xpk16.xpk16_ok
#print axioms Harness.Sha2.Xpk16.root_eq
#print axioms Harness.Sha2.Xpk24.xpk24_ok
#print axioms Harness.Sha2.Xpk24.root_eq
#print axioms Harness.Sha2.Xpk32.xpk32_ok
#print axioms Harness.Sha2.Xpk32.root_eq
#print axioms Harness.Sha2.Mgf.mgf1_iv
#print axioms Harness.Sha2.Thash16.thash_ok
#print axioms Harness.Sha2.Thash16.reference
#print axioms Harness.Sha2.Thash24.thash_ok
#print axioms Harness.Sha2.Thash24.reference
#print axioms Harness.Sha2.Thash32.thash_ok
#print axioms Harness.Sha2.Thash32.reference
#print axioms Harness.Sha2.HMsg16.hMsg16_ok
#print axioms Harness.Sha2.HMsg16.reference
#print axioms Harness.Sha2.HMsg24.hMsg24_ok
#print axioms Harness.Sha2.HMsg24.reference
#print axioms Harness.Sha2.HMsg32.hMsg32_ok
#print axioms Harness.Sha2.HMsg32.reference
#print axioms Harness.Sha2.PrfMsg16.prfMsg16_ok
#print axioms Harness.Sha2.PrfMsg16.reference
#print axioms Harness.Sha2.PrfMsg24.prfMsg24_ok
#print axioms Harness.Sha2.PrfMsg24.reference
#print axioms Harness.Sha2.PrfMsg32.prfMsg32_ok
#print axioms Harness.Sha2.PrfMsg32.reference
#print axioms Harness.Sha2.FBatch16.fBatch16_ok
#print axioms Harness.Sha2.FBatch16.reference
#print axioms Harness.Sha2.Fors16.fors16_ok
#print axioms Harness.Sha2.FBatch24.fBatch24_ok
#print axioms Harness.Sha2.FBatch24.reference
#print axioms Harness.Sha2.Fors24.fors24_ok
#print axioms Harness.Sha2.FBatch32.fBatch32_ok
#print axioms Harness.Sha2.FBatch32.reference
#print axioms Harness.Sha2.Fors32.fors32_ok

-- Whole-ELF ElfCorrect proofs (start -> harness_main -> exit 0, exact stdout)
#print axioms Harness.Main.keygen_correct_spec
#print axioms Harness.Main.keygen_correct_spec_128s
#print axioms Harness.Main.keygen_correct_spec_192f
#print axioms Harness.Main.keygen_correct_spec_192s
#print axioms Harness.Main.keygen_correct_spec_256f
#print axioms Harness.Main.keygen_correct_spec_256s
#print axioms Harness.Main.keygen_correct_spec_sha2_128s
#print axioms Harness.Main.keygen_correct_spec_sha2_128f
#print axioms Harness.Main.keygen_correct_spec_sha2_192s
#print axioms Harness.Main.keygen_correct_spec_sha2_192f
#print axioms Harness.Main.keygen_correct_spec_sha2_256s
#print axioms Harness.Main.keygen_correct_spec_sha2_256f
#print axioms Harness.Main.verify_correct_spec_128f
#print axioms Harness.Main.verify_correct_spec_128s
#print axioms Harness.Main.verify_correct_spec_192f
#print axioms Harness.Main.verify_correct_spec_192s
#print axioms Harness.Main.verify_correct_spec_256f
#print axioms Harness.Main.verify_correct_spec_256s
#print axioms Harness.Sha2.Vfy16.vfy16_ok
#print axioms Harness.Sha2.Vfy24.vfy24_ok
#print axioms Harness.Sha2.Vfy32.vfy32_ok
#print axioms Harness.Main.verify_correct_spec_sha2_128s
#print axioms Harness.Main.verify_correct_spec_sha2_128f
#print axioms Harness.Main.verify_correct_spec_sha2_192s
#print axioms Harness.Main.verify_correct_spec_sha2_192f
#print axioms Harness.Main.verify_correct_spec_sha2_256s
#print axioms Harness.Main.verify_correct_spec_sha2_256f
#print axioms Harness.Main.sign_correct_spec_128s
#print axioms Harness.Main.sign_correct_spec_128f
#print axioms Harness.Main.sign_correct_spec_192s
#print axioms Harness.Main.sign_correct_spec_192f
#print axioms Harness.Main.sign_correct_spec_256s
#print axioms Harness.Main.sign_correct_spec_256f

-- SHA-2 signing and the joint entry-to-exit statement for both families
#print axioms Harness.Sha2.Sign16.sign16_ok
#print axioms Harness.Sha2.Sign24.sign24_ok
#print axioms Harness.Sha2.Sign32.sign32_ok
#print axioms Harness.Main.sign_correct_spec_sha2_128s
#print axioms Harness.Main.sign_correct_spec_sha2_128f
#print axioms Harness.Main.sign_correct_spec_sha2_192s
#print axioms Harness.Main.sign_correct_spec_sha2_192f
#print axioms Harness.Main.sign_correct_spec_sha2_256s
#print axioms Harness.Main.sign_correct_spec_sha2_256f
#print axioms Harness.Main.slh_dsa_correct

-- Portable SHA-256: caller, callee, linked data and the independent inventories
#print axioms Harness.Sha2.Portable.schedule_ok
#print axioms Harness.Sha2.Portable.compress_portable_ok
#print axioms Harness.Sha2.Portable.constants_eq_elf
#print axioms Harness.Sha2.Portable.constants_loaded
#print axioms Harness.Sha2.Portable.same_words
#print axioms Harness.Sha2.Portable.same_constants
