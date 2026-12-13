import Harness.Sha2.PrfMsg24Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg24PadJoin
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem getPads (s : State) (hms : MemsetOk) (key : List (BitVec 8)) (hk : key.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d2b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21d39c#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 320#64) →
      t.readReg64 (.gpr 1#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 2#5) = (s.sp + 64#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 23#5) = 128#64 →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      ((0x124465a#64 ↦ₛ key) ∗
       memRegion s.sp 16 ∗
       ((s.sp + 64#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 192#64) ↦ₛ (mask 0x5c#8 key)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x124465a#64 ↦ₛ key) ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 64#64) 128 ∗
       memRegion (s.sp + 192#64) 128 ∗ F) post := by
  have hcode := prfMsg24_hasCode
  rw [memRegion_split' (b := (s.sp + 64#64)) (N := 128) (n := 24) (k := 104)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 192#64)) (N := 128) (n := 24) (k := 104)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  wp_sym_steps 5
  refine Mgf.pf (by sep_focus) (call_memset hms _ (s.sp + 88#64) 0x36#8 104 (by decide) _ 0x21d2c4#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua xus cu _
  have us : u.sp = s.sp := by simp only [wp_norm,xus]
  wp_sym_steps 5
  refine Mgf.pf (by sep_focus) (call_memset hms _ (s.sp + 216#64) 0x5c#8 104 (by decide) _ 0x21d2d8#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm,us]
  · simp [wp_norm]
  · simp [wp_norm]
  intro v vp vr va xvs cv _
  have vs : v.sp = s.sp := by simp only [wp_norm,xvs, us]
  refine Harness.Sha2.Sched.pre_eq ?_ (pad v key hk F target post vp vr va ?_)
  · rw [vs];frame_perm
  intro t tp tr ta ts tl t0 t1 t2 t3 t4 t22 t23 kt
  rw [vs] at ts t0 t2 ⊢
  refine next t tp tr ta ts tl t0 t1 t2 t3 t4 t22 t23 ?_
  refine ⟨fun r h => ?_,trivial,?_⟩
  · rw [kt.1 _ h]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [wp_norm, cv.1, cu.1]
    · simp only [wp_norm, cv.2.1, cu.2.1]
    · simp only [wp_norm, cv.2.2.1, cu.2.2.1]
    · simp only [wp_norm, cv.2.2.2.2.2.1, cu.2.2.2.2.2.1]
    · simp only [wp_norm, cv.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1]
    · simp only [wp_norm, cv.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, cv.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, cv.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.1]
  · simp only [wp_norm, kt.2.2,cv.2.2.2.2.2.2.2.2.2.2.2,cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.PrfMsg24
