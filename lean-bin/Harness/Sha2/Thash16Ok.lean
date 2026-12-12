import Harness.Sha2.Thash16Code
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Kg16Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Thash16Body
import Harness.Sha2.Arena
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem space (s0 : State) :
    stackFrameAt s0.sp 864 =
      (stackFrameAt (s0.sp - 144#64) 720 ∗
       memRegion (s0.sp - 144#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 8#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 16#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 24#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 32#64) 32 ∗
       memRegion ((s0.sp - 144#64) + 64#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 72#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 80#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 88#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 96#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 104#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 112#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 120#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 128#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 136#64) 8) := by
  rw [show 864 = 144+720 from rfl, stackFrameAt_split _ 144 720,
    stackFrameAt_eq_memRegion _ 144]
  change memRegion (s0.sp - 144#64) 144 ∗ _ = _
  rw [memRegion_split' (b := (s0.sp - 144#64)) (N := 144) (n := 8) (k := 136)
      (b' := ((s0.sp - 144#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 8#64)) (N := 136) (n := 8) (k := 128)
      (b' := ((s0.sp - 144#64) + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 16#64)) (N := 128) (n := 8) (k := 120)
      (b' := ((s0.sp - 144#64) + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 24#64)) (N := 120) (n := 8) (k := 112)
      (b' := ((s0.sp - 144#64) + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 32#64)) (N := 112) (n := 32) (k := 80)
      (b' := ((s0.sp - 144#64) + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 64#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((s0.sp - 144#64) + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 72#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((s0.sp - 144#64) + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 80#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((s0.sp - 144#64) + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 88#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((s0.sp - 144#64) + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 96#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((s0.sp - 144#64) + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 104#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((s0.sp - 144#64) + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 112#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((s0.sp - 144#64) + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 120#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 144#64) + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 144#64) + 128#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 144#64) + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

set_option maxHeartbeats 6000000 in
theorem release (s0 : State) (off : Nat) (msg : List (BitVec 8)) :
    ((((s0.sp - 144#64) + 64#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       (((s0.sp - 144#64) + 80#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       (((s0.sp - 144#64) + 88#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       (((s0.sp - 144#64) + 96#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       (((s0.sp - 144#64) + 104#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       (((s0.sp - 144#64) + 112#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       (((s0.sp - 144#64) + 120#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       (((s0.sp - 144#64) + 128#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       (((s0.sp - 144#64) + 136#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
       memRegion (s0.sp - 144#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 72#64) 8 ∗
       (((s0.sp - 144#64) + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       (((s0.sp - 144#64) + 16#64) ↦₆₄ (newPtr1 (off+22))) ∗
       (((s0.sp - 144#64) + 24#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       memRegion ((s0.sp - 144#64) + 32#64) 32 ∗
       stackFrameAt (s0.sp - 144#64) 720) ⊢ stackFrameAt s0.sp 864 := by
  rw [space]
  refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right
    (P := stackFrameAt (s0.sp - 144#64) 720) (Q := memRegion (s0.sp - 144#64) 8 ∗
       (((s0.sp - 144#64) + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       (((s0.sp - 144#64) + 16#64) ↦₆₄ (newPtr1 (off+22))) ∗
       (((s0.sp - 144#64) + 24#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       memRegion ((s0.sp - 144#64) + 32#64) 32 ∗
       (((s0.sp - 144#64) + 64#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       memRegion ((s0.sp - 144#64) + 72#64) 8 ∗
       (((s0.sp - 144#64) + 80#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       (((s0.sp - 144#64) + 88#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       (((s0.sp - 144#64) + 96#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       (((s0.sp - 144#64) + 104#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       (((s0.sp - 144#64) + 112#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       (((s0.sp - 144#64) + 120#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       (((s0.sp - 144#64) + 128#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       (((s0.sp - 144#64) + 136#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) ?_)
  · frame_perm
  · repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion

/-- Hash the concatenated FORS roots under their compressed address.
The state is arbitrary and the allocation bound includes the initial
address buffer, reallocation, and scratch space used by the hash. -/
def thashSpec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 32) × List (BitVec 8) × Nat) where
  pre := fun (out, seed, a, mp, layer, tree, typ, kp, w2, w3, st, msg, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧
     s0.readReg64 (.gpr 1#5) = seed ∧
     s0.readReg64 (.gpr 2#5) = a ∧
     s0.readReg64 (.gpr 3#5) = mp ∧
     s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 msg.length ∧
     st.length = 8 ∧
     22 < msg.length ∧
     off+msg.length+2092 ≤ 0x1000000⌝ ∗
      memRegion out 16 ∗
       Ad a layer tree typ kp w2 w3 ∗
       ((seed + 64#64) ↦ₛ enc32 st) ∗
       KTab ∗
       Tables ∗
       Tab2 ∗
       (mp ↦ₛ msg) ∗
       HeapAt off ∗
       stackFrameAt s0.sp 864
  post := fun (out, seed, a, mp, layer, tree, typ, kp, w2, w3, st, msg, off) s0 _ =>
    ((out ↦ₛ (SF256.sha256From st 64 (adc layer tree typ kp w2 w3 ++ msg)).take 16) ∗
       Ad a layer tree typ kp w2 w3 ∗
       ((seed + 64#64) ↦ₛ enc32 st) ∗
       KTab ∗
       Tables ∗
       Tab2 ∗
       (mp ↦ₛ msg)) ∗
       stackFrameAt s0.sp 864 ∗
       Buf.spent off (msg.length+1068)

theorem reference (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16)
    (pk msg : List (BitVec 8)) (hp : pk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    (SF256.sha256From (seedSt pk) 64 (adc layer tree typ kp w2 w3 ++ msg)).take 16 =
      Spec.T p pk (toSpec layer tree typ kp w2 w3) msg := by
  rw [T_eq p hf hn pk _ _ hp];rfl

set_option maxHeartbeats 10000000 in
theorem thash_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x219f40#64 thashSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, seed, a, mp, layer, tree, typ, kp, w2, w3, st, msg, off⟩ R s0 hpc hrun hpre hal
  simp only [thashSpec] at hpre
  rw [sepConj_assoc,satisfies_pure_sepConj] at hpre
  obtain ⟨⟨x0,x1,x2,x3,x4,hst,hl,hf⟩,mem⟩ := hpre
  rw [space] at mem
  refine ⟨_, Satisfies.mono (Entails.of_eq ?_) mem, pro s0 out seed a mp msg.length
    layer tree typ kp w2 w3
    (memRegion (s0.sp - 144#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 72#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 32#64) 32 ∗
       stackFrameAt (s0.sp - 144#64) 720 ∗
     ((seed + 64#64) ↦ₛ enc32 st) ∗
     KTab ∗
     Tables ∗
     Tab2 ∗
     (mp ↦ₛ msg) ∗
     memRegion out 16 ∗
     HeapAt off) _ _ hpc hrun hal x0 x1 x2 x3 x4 ?_⟩
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 u19 u20 u21 u22 u23 u24 u25 u26 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (body hms hmc u out seed a mp layer tree typ kp w2 w3 st msg off hst hl hf
    ((((s0.sp - 144#64) + 64#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       (((s0.sp - 144#64) + 80#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       (((s0.sp - 144#64) + 88#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       (((s0.sp - 144#64) + 96#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       (((s0.sp - 144#64) + 104#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       (((s0.sp - 144#64) + 112#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       (((s0.sp - 144#64) + 120#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       (((s0.sp - 144#64) + 128#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       (((s0.sp - 144#64) + 136#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
     memRegion (s0.sp - 144#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 72#64) 8) _ _ up ur ua ul
    (by rw [us,u0]) u1 u2 u3 u4 u19 u20 u21 u22 u23 u24 u25 u26 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs kv
  refine Harness.Sha2.Sched.pre_eq ?_ (epi s0 v
    (memRegion (s0.sp - 144#64) 8 ∗
       memRegion ((s0.sp - 144#64) + 72#64) 8 ∗
     (((s0.sp - 144#64) + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       (((s0.sp - 144#64) + 16#64) ↦₆₄ (newPtr1 (off+22))) ∗
       (((s0.sp - 144#64) + 24#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       memRegion ((s0.sp - 144#64) + 32#64) 32 ∗
       stackFrameAt (s0.sp - 144#64) 720 ∗
       ((newPtr1 off) ↦ₛ adc layer tree typ kp w2 w3) ∗
       ((newPtr1 (off+22)) ↦ₛ (adc layer tree typ kp w2 w3 ++ msg)) ∗
       SF256.HeapPost (off+22+(22+msg.length)) ∗
     (out ↦ₛ (SF256.sha256From st 64 (adc layer tree typ kp w2 w3 ++ msg)).take 16) ∗
       ((seed + 64#64) ↦ₛ enc32 st) ∗
       KTab ∗
       Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       (mp ↦ₛ msg)) _ vp vr va (vs.trans us) (ku.trans kv) ?_)
  · rw [us];frame_perm
  intro t _ _ ts ct
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h, ts, ct⟩
  simp only [thashSpec]
  refine Entails.trans (Entails.of_eq ?_) (sepConj_mono (Entails.refl _) (sepConj_mono (release s0 off msg) (Q := ((newPtr1 off) ↦ₛ adc layer tree typ kp w2 w3) ∗
       ((newPtr1 (off+22)) ↦ₛ (adc layer tree typ kp w2 w3 ++ msg)) ∗
       SF256.HeapPost (off+22+(22+msg.length))) ?_))
  · frame_perm
  · exact Buf.finish off (adc layer tree typ kp w2 w3) (adc layer tree typ kp w2 w3 ++ msg) 22 (22+msg.length) 1024 (msg.length+1068)
      (adc_length ..) (by rw [List.length_append,adc_length]) (by omega) (by omega)

end Harness.Sha2.Thash16
