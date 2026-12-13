import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Deposit
import Harness.Sha2.FBatch32Core
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32
arm64_proof_prelude

namespace Reduce

set_option maxRecDepth 28000 in
set_option maxHeartbeats 22000000 in
theorem feedBack (s : State) (d : Info) (out : BitVec 64) (j m : Nat) (v : Spec.SHA512.State) (hj : j < m) (hm : m ≤ 64) (ho : out = (s.sp + BitVec.ofNat 64 (9472+32*j)))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ce0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Finish s d m j) (u : RoundState s v) (hb : s.readReg64 (.gpr 13#5) = v.2.1)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x229e14#64 else 0x2298ac#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Step t d m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦ₛ feed d v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ F) post := by
  rw [memRegion_split' (b := out) (N := 32) (n := 1) (k := 31)
      (b' := (out + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := (out + 1#64)) (N := 31) (n := 1) (k := 30)
      (b' := (out + 2#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 2#64)) (N := 30) (n := 1) (k := 29)
      (b' := (out + 3#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 3#64)) (N := 29) (n := 1) (k := 28)
      (b' := (out + 4#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 4#64)) (N := 28) (n := 1) (k := 27)
      (b' := (out + 5#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 5#64)) (N := 27) (n := 1) (k := 26)
      (b' := (out + 6#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 6#64)) (N := 26) (n := 1) (k := 25)
      (b' := (out + 7#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 7#64)) (N := 25) (n := 1) (k := 24)
      (b' := (out + 8#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 8#64)) (N := 24) (n := 1) (k := 23)
      (b' := (out + 9#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 9#64)) (N := 23) (n := 1) (k := 22)
      (b' := (out + 10#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 10#64)) (N := 22) (n := 1) (k := 21)
      (b' := (out + 11#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 11#64)) (N := 21) (n := 1) (k := 20)
      (b' := (out + 12#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 12#64)) (N := 20) (n := 1) (k := 19)
      (b' := (out + 13#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 13#64)) (N := 19) (n := 1) (k := 18)
      (b' := (out + 14#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 14#64)) (N := 18) (n := 1) (k := 17)
      (b' := (out + 15#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 15#64)) (N := 17) (n := 1) (k := 16)
      (b' := (out + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 16#64)) (N := 16) (n := 1) (k := 15)
      (b' := (out + 17#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 17#64)) (N := 15) (n := 1) (k := 14)
      (b' := (out + 18#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 18#64)) (N := 14) (n := 1) (k := 13)
      (b' := (out + 19#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 19#64)) (N := 13) (n := 1) (k := 12)
      (b' := (out + 20#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 20#64)) (N := 12) (n := 1) (k := 11)
      (b' := (out + 21#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 21#64)) (N := 11) (n := 1) (k := 10)
      (b' := (out + 22#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 22#64)) (N := 10) (n := 1) (k := 9)
      (b' := (out + 23#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 23#64)) (N := 9) (n := 1) (k := 8)
      (b' := (out + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 24#64)) (N := 8) (n := 1) (k := 7)
      (b' := (out + 25#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 25#64)) (N := 7) (n := 1) (k := 6)
      (b' := (out + 26#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 26#64)) (N := 6) (n := 1) (k := 5)
      (b' := (out + 27#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 27#64)) (N := 5) (n := 1) (k := 4)
      (b' := (out + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 28#64)) (N := 4) (n := 1) (k := 3)
      (b' := (out + 29#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 29#64)) (N := 3) (n := 1) (k := 2)
      (b' := (out + 30#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (out + 30#64)) (N := 2) (n := 1) (k := 1)
      (b' := (out + 31#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc,memRegion_one,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z31 => ?_
  refine SepWP.exists_elim fun z30 => ?_
  refine SepWP.exists_elim fun z29 => ?_
  refine SepWP.exists_elim fun z28 => ?_
  refine SepWP.exists_elim fun z27 => ?_
  refine SepWP.exists_elim fun z26 => ?_
  refine SepWP.exists_elim fun z25 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z23 => ?_
  refine SepWP.exists_elim fun z22 => ?_
  refine SepWP.exists_elim fun z21 => ?_
  refine SepWP.exists_elim fun z20 => ?_
  refine SepWP.exists_elim fun z19 => ?_
  refine SepWP.exists_elim fun z18 => ?_
  refine SepWP.exists_elim fun z17 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z15 => ?_
  refine SepWP.exists_elim fun z14 => ?_
  refine SepWP.exists_elim fun z13 => ?_
  refine SepWP.exists_elim fun z12 => ?_
  refine SepWP.exists_elim fun z11 => ?_
  refine SepWP.exists_elim fun z10 => ?_
  refine SepWP.exists_elim fun z9 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z7 => ?_
  refine SepWP.exists_elim fun z6 => ?_
  refine SepWP.exists_elim fun z5 => ?_
  refine SepWP.exists_elim fun z4 => ?_
  refine SepWP.exists_elim fun z3 => ?_
  refine SepWP.exists_elim fun z2 => ?_
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine deposit s d out j m v z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 hj hm ho F target post hpc hrun hal r u hb ?_
  intro t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  simp only [feed,Xpk32.asBytes,unpack64,List.cons_append,List.nil_append,pointsToBytes_cons,pointsToBytes_nil,
    sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  exact next t

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem closeHash (s : State) (d : Info) (hmc : MemcpyOk) (j m : Nat) (hj : j < m) (hm : m ≤ 64)
    (blk : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229bcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (x8 : s.readReg64 (.gpr 8#5) = 0#64) (r : Work s d j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x229e14#64 else 0x2298ac#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Step t d m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       memRegion (s.sp + 14208#64) 640 ∗
       ((s.sp + BitVec.ofNat 64 (9472+32*j)) ↦ₛ truncH (Spec.SHA512.compress (seedSt512 d.pk) blk)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       ((s.sp + 14208#64) ↦ₛ enc64 (Spec.SHA512.blockWords blk)) ∗
       ((s.sp + 14336#64) ↦ₛ List.replicate 512 0#8) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*j)) 32 ∗ F) post := by
  refine C512.pre_eq ?_ (compress s d hmc m j blk (memRegion (s.sp + BitVec.ofNat 64 (9472+32*j)) 32 ∗ F)
    target post hpc hrun hal x8 r ?_)
  · frame_perm
  intro u up ur ua us fu ru hb cu
  refine C512.pre_eq ?_ (feedBack u d (s.sp + BitVec.ofNat 64 (9472+32*j)) j m _ hj hm (by rw [us])
    (Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       memRegion (s.sp + 14208#64) 640 ∗ F) target post up ur ua fu ru hb ?_)
  · frame_perm
  intro t tp tr ta ts rt ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [feed_eq]
  frame_perm

end Reduce

end Harness.Sha2.FBatch32
