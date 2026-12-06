import Prehash.Digest
import X86platform.Fors
import Shakebatch.X86SegmentedVerify

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  PlatformProof.replay `X86Prehash
    (X86Platform.calls ++ slhdsa.ShakeBatch.X86Native.verifyBindings)
    #[`slhdsa.prehash.digest.hash_slh_verify_prehashed_spec,
      `slhdsa.prehash.digest.hash_slh_verify_spec]
    (extraModules := [`Prehash, `Prehashdigest, `Cachepath, `Shakeopt])

#print axioms X86Prehash.slhdsa.prehash.digest.hash_slh_verify_prehashed_spec
#print axioms X86Prehash.slhdsa.prehash.digest.hash_slh_verify_spec
