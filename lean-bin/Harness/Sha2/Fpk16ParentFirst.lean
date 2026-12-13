import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentHead
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

theorem firstMove (s : State) (d : Args) (j : Nat) (a : List (BitVec 8)) (ha : a.length = 16)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216f54#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 2784#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k))
    (x27 : s.readReg64 (.gpr 27#5) = (s.sp + 544#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x217008#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d j 1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 566#64) ↦ₛ a) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗

       ((s.sp + 3064#64) ↦ₛ a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 566#64) ↦ₛ a) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 3064#64) 16 ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, a = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :=
    match a, ha with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩
  rw [memRegion_split' (b := (s.sp + 3064#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 3072#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  simp only [sepConj_assoc]
  refine firstWords s d j b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 g F target post hpc hrun hal x21 x24 x25 x27 x28 ?_
  intro t tp tr ta ts rt ct w0 w1 hw0 hw1
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct)
  simp only [pointsTo64_eq_pointsToBytes,hw0,hw1,pointsToBytes_cons,pointsToBytes_nil,
    sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]


end Path

end Harness.Sha2.Fpk16
