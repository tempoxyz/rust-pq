import Harness.Sha2.PrfMsg24Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg24Math
import Harness.Sha2.PrfWide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
theorem hashes (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (key input : List (BitVec 8))
    (p : BitVec 64) (len off : Nat) (hk : key.length = 24) (hl : input.length = 24+len)
    (hf : off+2048 ≤ 0x1000000) (hm : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220dcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x21d39c#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 320#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0x2002b0#64)
    (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 64#64))
    (x3 : s.readReg64 (.gpr 3#5) = 128#64)
    (x4 : s.readReg64 (.gpr 4#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = 0x2002b0#64)
    (x23 : s.readReg64 (.gpr 23#5) = 128#64)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (x21 : s.readReg64 (.gpr 21#5) = 24#64)
    (next : ∀ t : State, t.pc = 0x21d3d0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = (s.sp + 448#64) →
      t.readReg64 (.gpr 23#5) = 128#64 → KeepRegsV [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 320#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 384#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 448#64) ↦ₛ (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)) ∗
       ((s.sp + 48#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 64#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 192#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       SF.HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 320#64) 64 ∗
       memRegion (s.sp + 384#64) 64 ∗
       memRegion (s.sp + 448#64) 64 ∗
       ((s.sp + 48#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 64#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 192#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       HeapAt off ∗ F) post := by
  have hcode := prfMsg24_hasCode
  refine Harness.Sha2.Sched.pre_eq ?_ (PrfWide.block hms hmc true s (s.sp + 320#64) 0x2002b0#64 (s.sp + 64#64) Spec.SHA512.H0 (mask 0x36#8 key) rfl (mask_len _ hk _)
    (memRegion (s.sp + 384#64) 64 ∗
       memRegion (s.sp + 448#64) 64 ∗
       ((s.sp + 48#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 192#64) ↦ₛ (mask 0x5c#8 key)) ∗
       HeapAt off ∗ F) 0x21d39c#64 target post hpc hrun hal lr x0 x1 x2 x3 x4 ?_)
  · frame_perm
  intro u up ur ua us cu
  have u20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len := by simp only [wp_norm, cu.2.1, x20]
  have u21 : u.readReg64 (.gpr 21#5) = 24#64 := by simp only [wp_norm, cu.2.2.1, x21]
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (Mgf.call_sf (Buf.from512 hms hmc) _ (s.sp + 448#64) (s.sp + 320#64) (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 p input off (SF.compress_length _ _) (by omega) hf
    (memRegion (s.sp + 384#64) 64 ∗
       ((s.sp + 48#64) ↦₆₄ p) ∗
       ((s.sp + 64#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 192#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗ F) 0x21d3b8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC,State.sp_writeReg64,State.sp_setMem,State.sp_setPState,reduceCtorEq,ite_false, C512.stateMem, ↓reduceIte, us];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm,us]
  · simp [wp_norm,us]
  · simp [wp_norm]
  · simp [wp_norm]
  · rw [hl,BitVec.ofNat_add];simp [wp_norm]
  intro v vp vr va xvs cv
  have vs : v.sp = s.sp := by simp only [wp_norm,xvs, us]
  have v22 : v.readReg64 (.gpr 22#5) = 0x2002b0#64 := by simp only [wp_norm, cv.2.2.2.1, cu.2.2.2.1, x22]
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (PrfWide.block hms hmc true _ (s.sp + 384#64) 0x2002b0#64 (s.sp + 192#64) Spec.SHA512.H0 (mask 0x5c#8 key) rfl (mask_len _ hk _)
    (((s.sp + 320#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 448#64) ↦ₛ (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)) ∗
       ((s.sp + 48#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 64#64) ↦ₛ (mask 0x36#8 key)) ∗
       SF.HeapPost off ∗ F) 0x21d3d0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC,State.sp_writeReg64,State.sp_setMem,State.sp_setPState,reduceCtorEq,ite_false, us, vs, C512.stateMem, ↓reduceIte];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,vr]
  · unfold State.spAligned at *; simpa [wp_norm] using va
  · simp [wp_norm]
  · simp [wp_norm,vs]
  · simp [wp_norm]
  · simp [wp_norm,vs]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct
  have ts : t.sp = s.sp := by simp only [wp_norm,xts, vs]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_)
  · simp only [State.sp_setPC,State.sp_writeReg64,State.sp_setMem,State.sp_setPState,reduceCtorEq,ite_false, vs];frame_perm
  · simp only [wp_norm,ct.2.1, cv.2.1,us]
  · simp only [wp_norm,ct.2.2.2.2.1, cv.2.2.2.2.1, cu.2.2.2.2.1,x23]
  · refine ⟨fun r h => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [wp_norm, ct.1, cv.1, cu.1]
      · simp only [wp_norm, ct.2.2.2.2.2.1, cv.2.2.2.2.2.1, cu.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cv.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.PrfMsg24
