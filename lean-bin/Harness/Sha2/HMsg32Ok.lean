import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg32First
import Harness.Sha2.HMsg32Tail
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

/-- H_msg on a context-encoded message. Non-emptiness follows from the two
domain bytes even when both the context and the user message are empty. -/
def hMsg32Spec : Spec (BitVec 64 × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (vec, m, pr, ps, pk, pm, r, seed, root, msg, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = vec ∧
      s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m ∧
      s0.readReg64 (.gpr 2#5) = pr ∧
      s0.readReg64 (.gpr 3#5) = ps ∧
      s0.readReg64 (.gpr 4#5) = pk ∧
      s0.readReg64 (.gpr 5#5) = pm ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length ∧
      r.length = 32 ∧ seed.length = 32 ∧ root.length = 32 ∧
      0 < msg.length ∧ msg.length < 2^32 ∧ 8 ≤ m ∧ m ≤ 64 ∧ off+10000 ≤ 0x1000000⌝ ∗
    memRegion vec 24 ∗ stackFrameAt s0.sp 2048 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       HeapAt off
  post := fun (vec, m, pr, ps, pk, pm, r, seed, root, msg, off) s0 _ =>
    ∃∗ cap : Nat, ∃∗ ptr : BitVec 64, ∃∗ last : Nat,
      ⌜m ≤ cap ∧ off ≤ last ∧ last ≤ off+5000⌝ ∗
      (vec ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vec + 8#64) ↦₆₄ ptr) ∗
      ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      (ptr ↦ₛ Spec.mgf1 Spec.sha512 64 (r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg)) m) ∗
      (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
      C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt last ∗ stackFrameAt s0.sp 2048 ∗ anyHeap

theorem reference (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32)
    (r seed root msg : List (BitVec 8)) :
    Spec.mgf1 Spec.sha512 64 (r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg)) p.m = Spec.Hmsg p r seed root msg := by
  rw [Spec.Hmsg,hf,hn]; rfl

set_option maxHeartbeats 16000000 in
theorem hMsg32_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x2241a0#64 hMsg32Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨vec, m, pr, ps, pk, pm, r, seed, root, msg, off⟩ R s0 hpc hrun hpre hal
  simp only [hMsg32Spec] at hpre
  rw [sepConj_assoc,satisfies_pure_sepConj] at hpre
  obtain ⟨⟨x0,x1,x2,x3,x4,x5,x6,hr,hs,hk,hp,hhi,hm,hm',hf⟩,mem⟩ := hpre
  refine ⟨_,Satisfies.mono (Entails.of_eq ?_) mem,toSeed s0 hms hmc vec pr ps pk pm m
    r seed root msg off hr hs hk hp hhi (by omega) (memRegion vec 24) _ _
    hpc hrun hal x0 x1 x2 x3 x4 x5 x6 ?_⟩
  · frame_perm
  intro u hi up ur ua us u19 u20 u21 u24 hlo htop cu
  refine toMgf s0 u vec m hi _ _ _ up ur ua hal us cu u19 u20 u21 u24 ?_
  intro t tp tr ta ts tl t0 t1 t2 t3 ct
  have hlen : (r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg)).length = 128 := by
    rw [List.length_append, List.length_append, hr, hs, Mgf.sha512_len]
  have hc : (m+63)/64 = 1 := by omega
  have split : stackFrameAt s0.sp 2048 =
      stackFrameAt s0.sp 1856 ∗ stackFrameAt (s0.sp - 1856#64) 192 :=
    stackFrameAt_split _ 1856 192
  refine SepWP.call_subroutine_frame (Mgf.mgf1_iv hms hmc)
    (x := (vec,newPtr1 hi,(r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg)),m,hi+128))
    (F := (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
      stackFrameAt (s0.sp - 1856#64) 192 ∗ memRegion (newPtr1 off) (hi-off))
    tp tr ta tl ?_ ?_ ?_ ?_
  · intro R' H
    simp only [Mgf.mgf1With]
    rw [sepConj_assoc,satisfies_pure_sepConj,ts,hlen,hc]
    refine ⟨⟨t0,t1,t2,t3,by decide,by omega,by omega⟩, Satisfies.mono ?_ H⟩
    refine Mgf.ent1 (by sep_focus) (release s0) ?_
    rw [split]
    exact Entails.of_eq (by frame_perm)
  · intro R' sf _ h
    simp only [Mgf.mgf1With, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Mgf.mgf1With, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf sp sr ss cs
    refine SepWP.done sp sr ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h,
      ss.trans ts,ct.trans cs⟩
    simp only [Mgf.mgf1With,hMsg32Spec,ts,split,sepExists_sepConj_left]
    refine Entails.sepExists_elim fun cap => Entails.sepExists_elim fun ptr =>
      Entails.sepExists_elim fun last => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hcap,hstart,hend⟩ => ?_
    rw [hlen,hc] at hend
    refine Entails.sepExists_right cap (Entails.sepExists_right ptr (Entails.sepExists_right last ?_))
    refine Entails.pure_right ⟨hcap,by omega,by omega⟩ ?_
    refine Mgf.ent1 (A := (newPtr1 hi ↦ₛ (r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg))) ∗
       memRegion (newPtr1 off) (hi-off) ∗ anyHeap) (by sep_focus) (entails_anyHeap _) ?_
    exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg32
