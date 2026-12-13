import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Move
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

def gSite : Nat → BitVec 64
  | 1 => 0x225a6c#64
  | 2 => 0x225a88#64
  | 3 => 0x225aa8#64
  | 4 => 0x225ac4#64
  | 5 => 0x225ae4#64
  | 6 => 0x225b00#64
  | 7 => 0x225b20#64
  | 8 => 0x225b3c#64
  | 9 => 0x225b5c#64
  | 10 => 0x225b78#64
  | 11 => 0x225b98#64
  | 12 => 0x225bb4#64
  | 13 => 0x225bd4#64
  | 14 => 0x225bf0#64
  | 15 => 0x225c10#64
  | 16 => 0x225c2c#64
  | 17 => 0x225c4c#64
  | 18 => 0x225c68#64
  | 19 => 0x225c88#64
  | 20 => 0x225ca4#64
  | 21 => 0x225cc4#64
  | 22 => 0x225ce0#64
  | 23 => 0x225d00#64
  | 24 => 0x225d1c#64
  | 25 => 0x225d3c#64
  | 26 => 0x225d58#64
  | 27 => 0x225d78#64
  | 28 => 0x225d94#64
  | 29 => 0x225db4#64
  | 30 => 0x225dd0#64
  | 31 => 0x225df0#64
  | 32 => 0x225e0c#64
  | 33 => 0x225e2c#64
  | 34 => 0x225e48#64
  | 35 => 0x225e60#64
  | _ => 0#64

theorem oneMove (i : Nat) (hi : 0 < i) (hm : i < 35) :
    Move i (gSite i) (gSite (i+1)) (0x224e8c#64) := by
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



end Harness.Sha2.Fpk32
