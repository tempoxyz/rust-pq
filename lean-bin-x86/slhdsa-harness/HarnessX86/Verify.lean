import HarnessX86.VElf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


/- Six whole-process verification results. The proofs include negative as
well as positive cryptographic results at the same successful exit status. -/
open Verify

theorem verify_shake_128s : VerifyCorrect 6 Spec.shake_128s :=
  (show ProgramOK v16 Spec.shake_128s 6 0x2006d8 0x2058ae from
    ⟨engine16s,constant16s,Wire.call6,send8ae,by decide,by decide⟩).elf

theorem verify_shake_128f : VerifyCorrect 7 Spec.shake_128f :=
  (show ProgramOK v16 Spec.shake_128f 7 0x2006b0 0x2058ae from
    ⟨engine16f,constant16f,Wire.call7,send8ae,by decide,by decide⟩).elf

theorem verify_shake_192s : VerifyCorrect 8 Spec.shake_192s :=
  (show ProgramOK v24 Spec.shake_192s 8 0x200728 0x2058f0 from
    ⟨engine24s,constant24s,Wire.call8,send8f0,by decide,by decide⟩).elf

theorem verify_shake_192f : VerifyCorrect 9 Spec.shake_192f :=
  (show ProgramOK v24 Spec.shake_192f 9 0x200700 0x2058f0 from
    ⟨engine24f,constant24f,Wire.call9,send8f0,by decide,by decide⟩).elf

theorem verify_shake_256s : VerifyCorrect 10 Spec.shake_256s :=
  (show ProgramOK v32 Spec.shake_256s 10 0x200778 0x2058cf from
    ⟨engine32s,constant32s,Wire.call10,send8cf,by decide,by decide⟩).elf

theorem verify_shake_256f : VerifyCorrect 11 Spec.shake_256f :=
  (show ProgramOK v32 Spec.shake_256f 11 0x200750 0x2058cf from
    ⟨engine32f,constant32f,Wire.call11,send8cf,by decide,by decide⟩).elf

end HarnessX86.Process
