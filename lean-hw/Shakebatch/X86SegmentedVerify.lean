import Shakebatch.X86NativeVerify
import Shakebatch.PortablePublic

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  PlatformProof.replay `X86NativeVerify
    slhdsa.ShakeBatch.X86Native.spongeBindings
    #[`slhdsa.ShakeBatch.X86Native.wots_spec,
      `slhdsa.ShakeBatch.X86Native.fors_spec,
      `slhdsa.ShakeBatch.X86Native.xmssSpec]
    [`Cachepath, `Shakeopt]

namespace slhdsa.ShakeBatch.X86Native

def verifyBindings : List (Lean.Name × Lean.Name) :=
  spongeBindings ++ [
    (`slhdsa.shake.fors.fors_pk_from_sig, `X86NativeVerify.slhdsa.ShakeBatch.X86Native.fors),
    (`slhdsa.Shake.fors_verify_spec, `X86NativeVerify.slhdsa.ShakeBatch.X86Native.fors_spec),
    (`slhdsa.Shake.shake_inst_fors_pk_from_sig_spec, `X86NativeVerify.slhdsa.ShakeBatch.X86Native.fors_spec),
    (`slhdsa.shake.xmss.xmss_pk_from_sig, `X86NativeVerify.slhdsa.ShakeBatch.X86Native.xmssPk),
    (`slhdsa.Shake.xmss_pk_from_sig_spec, `X86NativeVerify.slhdsa.ShakeBatch.X86Native.xmssSpec)
  ]

end slhdsa.ShakeBatch.X86Native

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  let roots := #[
    `SegmentedPublic.slhdsa.shake_128s.verify_spec,
    `SegmentedPublic.slhdsa.shake_128f.verify_spec,
    `SegmentedPublic.slhdsa.shake_192s.verify_spec,
    `SegmentedPublic.slhdsa.shake_192f.verify_spec,
    `SegmentedPublic.slhdsa.shake_256s.verify_spec,
    `SegmentedPublic.slhdsa.shake_256f.verify_spec
  ]
  PlatformProof.replay `NativeShakeX86Verify
    slhdsa.ShakeBatch.X86Native.verifyBindings
    roots [`Cachepath, `Shakeopt]
