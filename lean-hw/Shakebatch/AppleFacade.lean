import Shakebatch.NativeFacade
import Shakebatch.AppleApi
open Lean Elab Command PlatformProof in
set_option maxHeartbeats 0 in
run_cmd liftCoreM <| replayWithContracts `NativeShakeAppleFacade (shakeBindings `slhdsa.ShakeBatch.Apple `KappleouterRust) shakeContracts shakeFacadeRoots []
