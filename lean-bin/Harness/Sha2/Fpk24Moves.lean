import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Move
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

def gSite : Nat → BitVec 64
  | 1 => 0x21eb68#64
  | 2 => 0x21eb84#64
  | 3 => 0x21eba4#64
  | 4 => 0x21ebc0#64
  | 5 => 0x21ebe0#64
  | 6 => 0x21ebfc#64
  | 7 => 0x21ec1c#64
  | 8 => 0x21ec38#64
  | 9 => 0x21ec58#64
  | 10 => 0x21ec74#64
  | 11 => 0x21ec94#64
  | 12 => 0x21ecb0#64
  | 13 => 0x21ecd0#64
  | 14 => 0x21ecec#64
  | 15 => 0x21ed0c#64
  | 16 => 0x21ed28#64
  | 17 => 0x21ed48#64
  | 18 => 0x21ed64#64
  | 19 => 0x21ed84#64
  | 20 => 0x21eda0#64
  | 21 => 0x21edc0#64
  | 22 => 0x21eddc#64
  | 23 => 0x21edfc#64
  | 24 => 0x21ee18#64
  | 25 => 0x21ee38#64
  | 26 => 0x21ee54#64
  | 27 => 0x21ee74#64
  | 28 => 0x21ee90#64
  | 29 => 0x21eeb0#64
  | 30 => 0x21eecc#64
  | 31 => 0x21eeec#64
  | 32 => 0x21ef08#64
  | 33 => 0x21ef28#64
  | 34 => 0x21ef44#64
  | 35 => 0x21ef5c#64
  | _ => 0#64

theorem oneMove (i : Nat) (hi : 0 < i) (hm : i < 35) :
    Move i (gSite i) (gSite (i+1)) (0x21e0d0#64) := by
  cases i
  · omega
  rename_i i
  cases i
  · exact mv1
  rename_i i
  cases i
  · exact mv2
  rename_i i
  cases i
  · exact mv3
  rename_i i
  cases i
  · exact mv4
  rename_i i
  cases i
  · exact mv5
  rename_i i
  cases i
  · exact mv6
  rename_i i
  cases i
  · exact mv7
  rename_i i
  cases i
  · exact mv8
  rename_i i
  cases i
  · exact mv9
  rename_i i
  cases i
  · exact mv10
  rename_i i
  cases i
  · exact mv11
  rename_i i
  cases i
  · exact mv12
  rename_i i
  cases i
  · exact mv13
  rename_i i
  cases i
  · exact mv14
  rename_i i
  cases i
  · exact mv15
  rename_i i
  cases i
  · exact mv16
  rename_i i
  cases i
  · exact mv17
  rename_i i
  cases i
  · exact mv18
  rename_i i
  cases i
  · exact mv19
  rename_i i
  cases i
  · exact mv20
  rename_i i
  cases i
  · exact mv21
  rename_i i
  cases i
  · exact mv22
  rename_i i
  cases i
  · exact mv23
  rename_i i
  cases i
  · exact mv24
  rename_i i
  cases i
  · exact mv25
  rename_i i
  cases i
  · exact mv26
  rename_i i
  cases i
  · exact mv27
  rename_i i
  cases i
  · exact mv28
  rename_i i
  cases i
  · exact mv29
  rename_i i
  cases i
  · exact mv30
  rename_i i
  cases i
  · exact mv31
  rename_i i
  cases i
  · exact mv32
  rename_i i
  cases i
  · exact mv33
  rename_i i
  cases i
  · exact mv34
  rename_i i
  omega



end Harness.Sha2.Fpk24
