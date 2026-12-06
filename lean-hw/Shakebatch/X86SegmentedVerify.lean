import Shakebatch.X86Wots
import Shakebatch.PortablePublic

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
    (PlatformProof.shakeBindings `slhdsa.ShakeBatch.X86 `KxouterRust ++
      [(`shake256.Sponge, `KxouterRust.shake256.Sponge)])
    roots [`Shakeopt]
