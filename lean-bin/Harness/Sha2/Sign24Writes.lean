import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Requests
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignRegs
import Harness.Shake.Sign24Epi
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem writeRandom (hmc : MemcpyOk) (s : State)
    (cap : Nat) (dst : BitVec 64) (part : List (BitVec 8)) (hpt : part.length = 24)
     (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21cbcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)

    (next : ∀ t : State, t.pc = 0x21cbe4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = 0#64 → KeepRegsV [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦ₛ part) ∗
       (dst ↦ₛ part) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦ₛ part) ∗
       memRegion dst 24 ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_memcpy_n hmc _ dst (s.sp + 416#64) part 24 hpt (by omega)
    (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗ F) 0x21cbe4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    (by simpa only [wp_norm] using ct.2.1) ?_)
  · frame_perm
  · refine ⟨fun r hr => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [wp_norm] using ct.1
      · simpa only [wp_norm] using ct.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.1
    · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem writeFors (hmc : MemcpyOk) (s : State) (len g : Nat) (src : BitVec 64)
    (cap : Nat) (dst : BitVec 64) (part : List (BitVec 8)) (hpt : part.length = g)
    (hg : g < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21d1f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 g)
    (x25 : s.readReg64 (.gpr 25#5) = src)
    (next : ∀ t : State, t.pc = 0x21cc10#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 cap → KeepRegsV [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (src ↦ₛ part) ∗
       ((dst + BitVec.ofNat 64 len) ↦ₛ part) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (src ↦ₛ part) ∗
       memRegion (dst + BitVec.ofNat 64 len) g ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 4
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_memcpy_n hmc _ (dst + BitVec.ofNat 64 len) src part g hpt (by omega)
    (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) 0x21cc10#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    (by simpa only [wp_norm] using ct.2.1) (by simpa only [wp_norm] using ct.2.2.2.1) ?_)
  · frame_perm
  · refine ⟨fun r hr => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [wp_norm] using ct.1
      · simpa only [wp_norm] using ct.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.1
    · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem writeHt (hmc : MemcpyOk) (s : State) (len g : Nat) (src : BitVec 64)
    (cap : Nat) (dst : BitVec 64) (part : List (BitVec 8)) (hpt : part.length = g)
    (hg : g < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21d21c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 g)
    (x19 : s.readReg64 (.gpr 19#5) = src)
    (next : ∀ t : State, t.pc = 0x21cc38#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len → KeepRegsV [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (src ↦ₛ part) ∗
       ((dst + BitVec.ofNat 64 len) ↦ₛ part) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (src ↦ₛ part) ∗
       memRegion (dst + BitVec.ofNat 64 len) g ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 3
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_memcpy_n hmc _ (dst + BitVec.ofNat 64 len) src part g hpt (by omega)
    (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) 0x21cc38#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    (by simpa only [wp_norm] using ct.2.1) ?_)
  · frame_perm
  · refine ⟨fun r hr => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [wp_norm] using ct.1
      · simpa only [wp_norm] using ct.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.1
      · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.1
    · simpa only [wp_norm] using ct.2.2.2.2.2.2.2.2.2.2.2

end Harness.Sha2.Sign24
