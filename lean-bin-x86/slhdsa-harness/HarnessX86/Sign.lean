import HarnessX86.SigElf
import HarnessX86.ShakeProcedure
import HarnessX86.Sig6
import HarnessX86.Sig8
import HarnessX86.Sig10
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


open Signing

theorem sign_shake_128s : SignCorrect 6 Spec.shake_128s := by
  have b : Wrapper Spec.shake_128s 6 0x219030 0x2006d8 0x2049bb 0x226afa :=
    ⟨Verify.constant16s,call6,enter6,send6,by decide,Verify.profile16s.valid⟩
  exact b.elf (PrfMsg.signer16s.procedure _ (by decide) (by decide))

theorem sign_shake_128f : SignCorrect 7 Spec.shake_128f := by
  have b : Wrapper Spec.shake_128f 7 0x219030 0x2006b0 0x204877 0x226aba :=
    ⟨Verify.constant16f,call7,enter7,send7,by decide,Verify.profile16f.valid⟩
  exact b.elf (PrfMsg.signer16f.procedure _ (by decide) (by decide))

theorem sign_shake_192s : SignCorrect 8 Spec.shake_192s := by
  have b : Wrapper Spec.shake_192s 8 0x21cab0 0x200728 0x204a92 0x226b7a :=
    ⟨Verify.constant24s,call8,enter8,send8,by decide,Verify.profile24s.valid⟩
  exact b.elf (PrfMsg.signer24s.procedure _ (by decide) (by decide))

theorem sign_shake_192f : SignCorrect 9 Spec.shake_192f := by
  have b : Wrapper Spec.shake_192f 9 0x21cab0 0x200700 0x20473c 0x226b3a :=
    ⟨Verify.constant24f,call9,enter9,send9,by decide,Verify.profile24f.valid⟩
  exact b.elf (PrfMsg.signer24f.procedure _ (by decide) (by decide))

theorem sign_shake_256s : SignCorrect 10 Spec.shake_256s := by
  have b : Wrapper Spec.shake_256s 10 0x2203b0 0x200778 0x204a2d 0x226bfa :=
    ⟨Verify.constant32s,call10,enter10,send10,by decide,Verify.profile32s.valid⟩
  exact b.elf (PrfMsg.signer32s.procedure _ (by decide) (by decide))

theorem sign_shake_256f : SignCorrect 11 Spec.shake_256f := by
  have b : Wrapper Spec.shake_256f 11 0x2203b0 0x200750 0x204661 0x226bba :=
    ⟨Verify.constant32f,call11,enter11,send11,by decide,Verify.profile32f.valid⟩
  exact b.elf (PrfMsg.signer32f.procedure _ (by decide) (by decide))
end HarnessX86.Process
