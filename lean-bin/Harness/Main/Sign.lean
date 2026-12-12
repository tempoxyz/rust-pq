import Harness.Main.SignShake
import Harness.Shake.Sign16Top
import Harness.Shake.Sign24Top
import Harness.Shake.Sign32Top

open Arm64.Process Harness.Shake

namespace Harness.Main

/- The pinned executable signs every valid SHAKE request. Each theorem starts
from the ELF loader, uses standard Linux I/O, and accounts for the complete
stdout stream and successful exit. No internal signing hypothesis remains. -/

theorem sign_correct_spec_128s :
    ElfCorrect Harness.elfBytes (Sign.Pre .s128) (Sign.Post .s128) :=
  Sign.correct .s128 Sign16.sign16_ok_128s

theorem sign_correct_spec_128f :
    ElfCorrect Harness.elfBytes (Sign.Pre .f128) (Sign.Post .f128) :=
  Sign.correct .f128 Sign16.sign16_ok_128f

theorem sign_correct_spec_192s :
    ElfCorrect Harness.elfBytes (Sign.Pre .s192) (Sign.Post .s192) :=
  Sign.correct .s192 Sign24.sign24_ok_192s

theorem sign_correct_spec_192f :
    ElfCorrect Harness.elfBytes (Sign.Pre .f192) (Sign.Post .f192) :=
  Sign.correct .f192 Sign24.sign24_ok_192f

theorem sign_correct_spec_256s :
    ElfCorrect Harness.elfBytes (Sign.Pre .s256) (Sign.Post .s256) :=
  Sign.correct .s256 Sign32.sign32_ok_256s

theorem sign_correct_spec_256f :
    ElfCorrect Harness.elfBytes (Sign.Pre .f256) (Sign.Post .f256) :=
  Sign.correct .f256 Sign32.sign32_ok_256f

end Harness.Main
