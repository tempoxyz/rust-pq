import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Kg16Ref
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round Harness.Sha2.Mgf
arm64_proof_prelude

def stream (seed : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  (List.range i).flatMap fun c => Spec.sha256 (seed ++ Spec.toByte c 4)

theorem stream_succ (seed : List (BitVec 8)) (i : Nat) :
    stream seed (i+1) = stream seed i ++ Spec.sha256 (seed ++ Spec.toByte i 4) := by
  simp [stream,List.range_succ]

theorem hashSize (data : List (BitVec 8)) : (Spec.sha256 data).length = 32 := by rw [SF256.sha256_eq]; simp only [SF256.sha256From,Kg16.digest_length,SF256.foldB_length _ _ (show Spec.SHA256.H0.length = 8 from rfl)]

theorem stream_length (seed : List (BitVec 8)) : ∀ i, (stream seed i).length = 32*i
  | 0 => rfl
  | i+1 => by rw [stream_succ, List.length_append, stream_length seed i, hashSize];omega

set_option maxHeartbeats 16000000 in
theorem counter (hms : MemsetOk) (hmc : MemcpyOk)
    (s : State) (bp : BitVec 64) (seed : List (BitVec 8)) (i off : Nat) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2163e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 26#5) = bp) (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 seed.length)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x200290#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (hi : i < 2 ^ 32) (hsl : seed.length < 2 ^ 24) (hoff : off + 2048 ≤ 0x1000000)
    (hnext : ∀ (s' : State) (off' : Nat),
      s'.pc = 0x216420#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5] s s' →
      off ≤ off' → off' ≤ off + 1024 →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 176#64) ↦ₛ Spec.sha256 (seed ++ Spec.toByte i 4)) ∗
          (SF256.stateMem true 0x200290#64 Spec.SHA256.H0) ∗ KTab ∗
          HeapAt off' ∗ stackFrameAt s.sp 720 ∗ anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((bp ↦ₛ seed) ∗ memRegion (bp + BitVec.ofNat 64 seed.length) 4 ∗
        memRegion (s.sp + 176#64) 32 ∗ (SF256.stateMem true 0x200290#64 Spec.SHA256.H0) ∗
        KTab ∗ HeapAt off ∗ stackFrameAt s.sp 720 ∗ F) post := by
  have hcode := hMsg16_hasCode
  rw [mr4]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b3 => SepWP.exists_elim fun b2 => SepWP.exists_elim fun b1 =>
    SepWP.exists_elim fun b0 => ?_
  simp only [sepConj_assoc]
  wp_sym_steps 15
  have hlen4 : (seed ++ Spec.toByte i 4).length = seed.length + 4 := by
    simp [Spec.toByte]
  refine SF256.pre_eq ?_ (Buf.call256_with true (Buf.iv256 hms hmc) _ (s.sp + 176#64) 0x200290#64 Spec.SHA256.H0 0 bp
    (seed ++ Spec.toByte i 4) off (by decide) (by rw [hlen4]; omega) hoff F 0x216420#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [pointsToBytes_append, ← ctr_bytes i hi, ← bytes4]
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, reduceCtorEq, ite_false,
      HeapAt, sepConj_assoc]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hlen4, BitVec.ofNat_add]
  intro s1 h1pc h1run h1al h1sp hcs1
  try simp only [wp_norm] at h1sp
  simp only [HeapPost, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun off' => ?_
  refine pf (P' := ⌜off ≤ off' ∧ off' ≤ off + 1024⌝ ∗ _) (by sep_focus)
    (SepWP.pure_elim fun hφ => ?_)
  refine SepWP.weaken_pre ?_ (hnext s1 off' h1pc h1run h1al ?_ ?_ hφ.1 hφ.2)
  · rw [sha256_eq]
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, reduceCtorEq, ite_false]
    refine ent2 (by sep_focus) (entails_anyHeap ((bp ↦ₛ (seed ++ Spec.toByte i 4)) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (off' - off))) ?_
    sep_entail
  · simpa [wp_norm] using h1sp
  · refine KeepRegsV.trans ?_ (KeepRegsV.of_calleeSaved (by decide) hcs1)
    refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]


end Harness.Sha2.HMsg16
