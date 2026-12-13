import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Move
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

def gSite : Nat → BitVec 64
  | 1 => 0x2177e8#64
  | 2 => 0x217804#64
  | 3 => 0x217820#64
  | 4 => 0x217838#64
  | 5 => 0x217854#64
  | 6 => 0x21786c#64
  | 7 => 0x217888#64
  | 8 => 0x2178a0#64
  | 9 => 0x2178bc#64
  | 10 => 0x2178d4#64
  | 11 => 0x2178f0#64
  | 12 => 0x21790c#64
  | 13 => 0x21792c#64
  | 14 => 0x217948#64
  | 15 => 0x217968#64
  | 16 => 0x217984#64
  | 17 => 0x2179a4#64
  | 18 => 0x2179c0#64
  | 19 => 0x2179e0#64
  | 20 => 0x2179fc#64
  | 21 => 0x217a1c#64
  | 22 => 0x217a38#64
  | 23 => 0x217a58#64
  | 24 => 0x217a74#64
  | 25 => 0x217a94#64
  | 26 => 0x217ab0#64
  | 27 => 0x217ad0#64
  | 28 => 0x217aec#64
  | 29 => 0x217b0c#64
  | 30 => 0x217b28#64
  | 31 => 0x217b48#64
  | 32 => 0x217b64#64
  | 33 => 0x217b84#64
  | 34 => 0x217ba0#64
  | 35 => 0x217bb4#64
  | _ => 0#64

def slotOf : Nat → BitVec 64
  | 1 => 0x150#64
  | 2 => 0x140#64
  | 3 => 0x118#64
  | 4 => 0x100#64
  | 5 => 0xf8#64
  | 6 => 0xf0#64
  | 7 => 0xe8#64
  | 8 => 0xe0#64
  | 9 => 0xd8#64
  | 10 => 0xd0#64
  | 11 => 0xc8#64
  | 12 => 0xc0#64
  | 13 => 0xb8#64
  | 14 => 0xb0#64
  | 15 => 0xa8#64
  | 16 => 0xa0#64
  | 17 => 0x98#64
  | 18 => 0x90#64
  | 19 => 0x88#64
  | 20 => 0x80#64
  | 21 => 0x78#64
  | 22 => 0x70#64
  | 23 => 0x68#64
  | 24 => 0x60#64
  | 25 => 0x58#64
  | 26 => 0x50#64
  | 27 => 0x48#64
  | 28 => 0x38#64
  | 29 => 0x30#64
  | 30 => 0x28#64
  | 31 => 0x20#64
  | 32 => 0x18#64
  | 33 => 0x10#64
  | 34 => 0x40#64
  | _ => 0#64

def gStop (k : Nat) := if k ≤ 10 then 0x216b64#64 else 0x217bb4#64

def Entry (sp : BitVec 64) (i : Nat) : SepProp :=
  ((sp + slotOf i) ↦₆₄ (sp + BitVec.ofNat 64 (3064+16*i)))

def TableAt (sp : BitVec 64) : Nat → SepProp
  | 0 => emp
  | j+1 => Entry sp (j+1) ∗ TableAt sp j

theorem tableFocus (sp : BitVec 64) (m i : Nat) (hi : 0 < i) (hm : i ≤ m) :
    ∃ R, TableAt sp m = Entry sp i ∗ R := by
  induction m with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j+1
    · subst i;exact ⟨_,rfl⟩
    obtain ⟨R,e⟩ := ih (by omega)
    refine ⟨Entry sp (j+1) ∗ R, ?_⟩
    rw [TableAt,e];ac_rfl

theorem oneMove (i : Nat) (hi : 0 < i) (hm : i < 35) :
    Move i (gSite i) (gSite (i+1)) (gStop (i+1)) (slotOf i) := by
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



end Harness.Sha2.Fpk16
