import Shakebatch.NativeFacade
import Shakebatch.X86Api
open Lean Elab Command PlatformProof in
set_option maxHeartbeats 0 in
run_cmd liftCoreM <| replayWithContracts `NativeShakeX86Facade (shakeBindings `slhdsa.ShakeBatch.X86 `KxouterRust) shakeContracts shakeFacadeRoots []
