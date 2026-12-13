import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16First
import Harness.Sha2.HMsg16Mask
import Harness.Sha2.HMsg16Return
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

/-- H_msg on a context-encoded message. Non-emptiness follows from the two
domain bytes even when both the context and the user message are empty. -/
def hMsg16Spec : Spec (BitVec 64 × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (vec, m, pr, ps, pk, pm, r, seed, root, msg, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = vec ∧
      s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m ∧
      s0.readReg64 (.gpr 2#5) = pr ∧
      s0.readReg64 (.gpr 3#5) = ps ∧
      s0.readReg64 (.gpr 4#5) = pk ∧
      s0.readReg64 (.gpr 5#5) = pm ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length ∧
      r.length = 16 ∧ seed.length = 16 ∧ root.length = 16 ∧
      0 < msg.length ∧ msg.length < 2^32 ∧ 8 ≤ m ∧ m ≤ 64 ∧ off+10000 ≤ 0x1000000⌝ ∗
    memRegion vec 24 ∗ stackFrameAt s0.sp 1280 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       HeapAt off
  post := fun (vec, m, pr, ps, pk, pm, r, seed, root, msg, off) s0 _ =>
    ∃∗ cap : Nat, ∃∗ ptr : BitVec 64, ∃∗ last : Nat,
      ⌜m ≤ cap ∧ off ≤ last ∧ last ≤ off+5000⌝ ∗
      (vec ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vec + 8#64) ↦₆₄ ptr) ∗
      ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      (ptr ↦ₛ Spec.mgf1 Spec.sha256 32 (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg)) m) ∗
      (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
      SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗ HeapAt last ∗ stackFrameAt s0.sp 1280 ∗ anyHeap

theorem reference (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16)
    (r seed root msg : List (BitVec 8)) :
    Spec.mgf1 Spec.sha256 32 (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg)) p.m = Spec.Hmsg p r seed root msg := by
  rw [Spec.Hmsg,hf,hn]; rfl

set_option maxHeartbeats 16000000 in
theorem hMsg16_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x215d24#64 hMsg16Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨vec, m, pr, ps, pk, pm, r, seed, root, msg, off⟩ R s0 hpc hrun hpre hal
  simp only [hMsg16Spec] at hpre
  rw [sepConj_assoc,satisfies_pure_sepConj] at hpre
  obtain ⟨⟨x0,x1,x2,x3,x4,x5,x6,hr,hs,hk,hp,hhi,hm,hm',hf⟩,mem⟩ := hpre
  refine ⟨_,Satisfies.mono (Entails.of_eq ?_) mem,toSeed s0 hms hmc vec pr ps pk pm m
    r seed root msg off hr hs hk hp hhi (by omega) (memRegion vec 24) _ _
    hpc hrun hal x0 x1 x2 x3 x4 x5 x6 ?_⟩
  · frame_perm
  intro u hi up ur ua us u19 u20 u21 u24 hlo htop cu
  have hlen : (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg)).length = 64 := by
    rw [List.length_append, List.length_append, hr, hs, hashSize]
  refine Harness.Sha2.Sched.pre_eq ?_ (finishMask u hms hmc vec (newPtr1 hi)
    (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg)) m (hi+64) hlen hm hm' (by omega)
    (Park s0 ∗ memRegion (s0.sp - 560#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 8#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 16#64) 64 ∗
       memRegion ((s0.sp - 560#64) + 80#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 88#64) 24 ∗
       memRegion ((s0.sp - 560#64) + 112#64) 32 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       memRegion (newPtr1 off) (hi-off) ∗ memRegion vec 24) _ _
    up ur ua u19 u20 u21 u24 ?_)
  · rw [us];frame_perm
  intro v ptr last vp vr va vs v19 v20 v21 h1 h2 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (returnMask s0 v vec ptr m
    (memRegion (s0.sp - 560#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 8#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 16#64) 64 ∗
       memRegion ((s0.sp - 560#64) + 80#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 88#64) 24 ∗
       memRegion ((s0.sp - 560#64) + 112#64) 32 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       ((newPtr1 hi) ↦ₛ (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg))) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       memRegion ((s0.sp - 560#64) + 144#64) 32 ∗
       memRegion ((s0.sp - 560#64) + 200#64) 232 ∗
       memRegion ((s0.sp - 560#64) + 432#64) 32 ∗
       stackFrameAt (s0.sp - 560#64) 720 ∗
       (ptr ↦ₛ Spec.mgf1 Spec.sha256 32 (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg)) m) ∗
       HeapAt last ∗
       anyHeap) _ vp vr va (vs.trans us) (cv.trans cu) v19 v20 v21 ?_)
  · rw [us];frame_perm
  intro t ts ct
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h, ts, ct⟩
  simp only [hMsg16Spec]
  refine Entails.sepExists_right m (Entails.sepExists_right ptr (Entails.sepExists_right last ?_))
  refine Entails.pure_right ⟨Nat.le_refl _,by omega,by omega⟩ ?_
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans
    (sepConj_mono (release s0) (Q := (vec ↦₆₄ BitVec.ofNat 64 m) ∗
       ((vec + 8#64) ↦₆₄ ptr) ∗
       ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗ SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
      HeapAt last ∗ (ptr ↦ₛ Spec.mgf1 Spec.sha256 32 (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg)) m) ∗
      memRegion (newPtr1 off) (hi-off) ∗ (newPtr1 hi ↦ₛ (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg))) ∗ anyHeap)
      (Entails.refl _)) ?_)
  · rw [memRegion_split' (b := ((s0.sp - 560#64) + 176#64)) (N := 256) (n := 24) (k := 232)
      (b' := ((s0.sp - 560#64) + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  · refine Mgf.ent1 (A := memRegion (newPtr1 off) (hi-off) ∗ (newPtr1 hi ↦ₛ (r ++ seed ++ Spec.sha256 (r ++ seed ++ root ++ msg))) ∗ anyHeap)
      (by sep_focus) (entails_anyHeap _) ?_
    exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
