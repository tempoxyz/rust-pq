import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg16Specs
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
theorem gather (s : State) (y : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214a70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (v0 : s.readVReg128 0#5 = 0xffffffffffffffff#64 ++ 0x3830282018100800#64)
    (v2 : s.readVReg128 2#5 = (y >>> 8) ++ (y >>> 0))
    (v3 : s.readVReg128 3#5 = (y >>> 24) ++ (y >>> 16))
    (v4 : s.readVReg128 4#5 = (y >>> 40) ++ (y >>> 32))
    (v5 : s.readVReg128 5#5 = (y >>> 56) ++ (y >>> 48))
    (next : SepWP Harness.Text.textProg target
      ((s.writeVReg128 0#5 (0#64 ++ y)).setPC 0x214a74#64) F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := sign16_hasCode
  wp_sym_steps 1
  have mix :
      0#128 |||
      (((s.readVReg128 2#5) >>> 0 &&& 255#128) <<< 0) |||
      (((s.readVReg128 2#5) >>> 64 &&& 255#128) <<< 8) |||
      (((s.readVReg128 3#5) >>> 0 &&& 255#128) <<< 16) |||
      (((s.readVReg128 3#5) >>> 64 &&& 255#128) <<< 24) |||
      (((s.readVReg128 4#5) >>> 0 &&& 255#128) <<< 32) |||
      (((s.readVReg128 4#5) >>> 64 &&& 255#128) <<< 40) |||
      (((s.readVReg128 5#5) >>> 0 &&& 255#128) <<< 48) |||
      (((s.readVReg128 5#5) >>> 64 &&& 255#128) <<< 56)
       ||| 0#128 ||| 0#128 ||| 0#128 ||| 0#128 ||| 0#128 ||| 0#128 ||| 0#128 ||| 0#128 =
      0#64 ++ y := by
    rw [v2,v3,v4,v5]
    clear hpc hrun hal next hcode v0 v2 v3 v4 v5
    bv_slice
  simp (config := {decide := true}) only [rv_pc,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    List.forIn_cons, List.forIn_nil, Id.run_pure, bind_pure, pure_bind, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceSub, Nat.zero_add, BitVec.reduceAnd, BitVec.reduceToNat,
    Nat.reduceDiv,Nat.reduceMod,ite_true,ite_false]
  rw [← mix] at next
  exact next

end Harness.Sha2.Sign16
