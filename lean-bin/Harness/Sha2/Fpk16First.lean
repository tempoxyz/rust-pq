import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Head
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

set_option maxHeartbeats 14000000 in
theorem firstMove (s : State) (d : Args) (a : List (BitVec 8)) (ha : a.length = 16)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21773c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 544#64))
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 566#64))
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 3080#64))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2177e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d 1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 566#64) ↦ₛ a) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 336#64) ↦₆₄ (s.sp + 3080#64)) ∗
       ((s.sp + 3064#64) ↦ₛ a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 566#64) ↦ₛ a) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 3064#64) 16 ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, a = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :=
    match a, ha with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩
  rw [memRegion_split' (b := (s.sp + 3064#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 3072#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine SepWP.exists_elim fun v => ?_
  simp only [sepConj_assoc]
  refine firstWords s d b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 v g F target post hpc hrun hal x19 x20 x21 x26 x28 ?_
  intro t tp tr ta ts rt ct w0 w1 hw0 hw1
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct)
  simp only [pointsTo64_eq_pointsToBytes,hw0,hw1,pointsToBytes_cons,pointsToBytes_nil,
    sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]

end Harness.Sha2.Fpk16
