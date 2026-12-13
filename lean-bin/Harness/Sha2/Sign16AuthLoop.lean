import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Auth
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem authLoop (hms : MemsetOk) (hmc : MemcpyOk) (d : Info) (i dig a : Nat)
    (data : List (BitVec 8)) (off0 : Nat)
    (g : Valid d 16) (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a) (hf : off0+4*((data ++ path d i dig a a).length) ≤ 0x1000000)
    (r : Nat) : ∀ (j : Nat) (s : State) (ptr : BitVec 64) (cap off : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j+r=a → Local d s.sp → VIo off0 cap (data ++ path d i dig a j).length off ptr →
    s.pc = (if j = a then 0x215440#64 else 0x2153d4#64) → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i →
      s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 dig →
      s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 j →
      s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (a-j) →
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((data ++ path d i dig a j).length) →
      s.readReg64 (.gpr 24#5) = ptr →
    (∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data ++ path d i dig a a).length off1 ptr1 → t.pc = 0x215440#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((data ++ path d i dig a a).length) →
      t.readReg64 (.gpr 24#5) = ptr1 → KeepRegsV [19#5, 21#5, 22#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 536#64) off0 cap1 ptr1 off1 (data ++ path d i dig a a) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((data ++ path d i dig a a).length)) ∗
       Env d ∗
       Work s.sp ∗
       memRegion (s.sp + 4848#64) 16 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 536#64) off0 cap ptr off (data ++ path d i dig a j) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((data ++ path d i dig a j).length)) ∗
       Env d ∗
       Work s.sp ∗
       memRegion (s.sp + 4848#64) 16 ∗ F) post := by
  induction r with
  | zero =>
    intro j s ptr cap off F target post h loc hv hp hr ha x22 x29 x23 x25 x20 x24 next
    rw [Nat.add_zero] at h
    subst j
    rw [ite_eq_left rfl] at hp
    exact next s cap ptr off hv hp hr ha rfl x20 x24 (by refine ⟨?_,trivial,rfl⟩;intro x hx;rfl)
  | succ r ih =>
    intro j s ptr cap off F target post h loc hv hp hr ha x22 x29 x23 x25 x20 x24 next
    have hj : j < a := by omega
    rw [ite_eq_right (by omega : j ≠ a)] at hp
    have room : off0+4*((data ++ path d i dig a j).length+16) ≤ 0x1000000 := by
      simp only [List.length_append,path_len] at hf ⊢
      omega
    refine authStep hms hmc s ptr off0 cap off (data ++ path d i dig a j) hv room
      d i dig a j g hA hD f hj loc F target post hp hr ha x22 x29 x23 x25 x20 ?_
    intro u cap1 ptr1 off1 hv1 up ur ua us u23 u25 u20 u24 ku
    have append : (data ++ path d i dig a (j+1)) = ((data ++ path d i dig a j) ++ FBatch16.node d j (i*2^(a-j)+(dig/2^j ^^^ 1))) := by rw [path_succ,List.append_assoc]
    have len : (data ++ path d i dig a (j+1)).length = (data ++ path d i dig a j).length+16 := by rw [append,List.length_append,FBatch16.node_len]
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (j+1) u ptr1 cap1 off1 F target post (by omega)
      (by rw [us];exact loc) (by rw [len];exact hv1)
      up ur ua ((ku.1 22#5 (by decide)).trans x22) ((ku.1 29#5 (by decide)).trans x29) u23 u25 (by rw [len];exact u20) u24 ?_)
    · rw [us,len,append]
    intro t c p o vi tp tr ta ts tl tm kt
    refine Harness.Sha2.Sched.pre_eq ?_ (next t c p o vi tp tr ta (ts.trans us) tl tm (ku.trans kt))
    rw [us]

end Harness.Sha2.Sign16
