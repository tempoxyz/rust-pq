import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentLoop
import Harness.Sha2.FBatch16Call
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

theorem applyH (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (sp ret : BitVec 64) (a m : Nat) (hm : m ≤ 128)
    (h : Nat) (lim : a+m < 2^32) (xs ys : List (BitVec 32)) (hx : xs.length = 128) (hy : ys.length = 128)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2185f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hs : s.sp = sp)
    (lr : s.readReg64 .lr = ret)
    (x0 : s.readReg64 (.gpr 0#5) = (d.seed + 64#64))
    (x1 : s.readReg64 (.gpr 1#5) = (sp + 240#64))
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 m)
    (x3 : s.readReg64 (.gpr 3#5) = (sp + 8432#64))
    (x4 : s.readReg64 (.gpr 4#5) = 128#64)
    (x5 : s.readReg64 (.gpr 5#5) = (sp + 8944#64))
    (x6 : s.readReg64 (.gpr 6#5) = 128#64)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true → t.sp = sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
      (((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((sp + 240#64) ↦ₛ rows (reduced d h) a m) ∗
       ((sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       KTab ∗
       stackFrameAt sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((sp + 240#64) ↦ₛ rows (msg d h) a m) ∗
       ((sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       KTab ∗
       stackFrameAt sp 816 ∗ F) post := by
  refine SepWP.call_subroutine_frame (Chain16.chain_with false false hms hmc)
    (x := ((d.seed + 64#64), seedSt d.pk, (sp + 240#64), rows (msg d h) a m, m,
        (sp + 8432#64), patched xs a 0 m, (sp + 8944#64), patched ys a 1 m)) (F := F)
    hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R hR
    simp only [Chain16.chainWith,Chain16.array,Bool.false_eq_true,↓reduceIte]
    rw [sepConj_assoc,satisfies_pure_sepConj,hs,patchLen hx _ _ _ hm,patchLen hy _ _ _ hm]
    refine ⟨⟨x0,x1,x2,x3,x4,x5,x6,seedSt_length _,lengthRows _ _ (msgLen d h) _ _,
      hm,hm,by omega,by decide,by decide⟩,by simpa only [sepConj_assoc] using hR⟩
  · intro R' sf _ h
    simp only [Chain16.chainWith,satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Chain16.chainWith,satisfies_pure_sepConj] at h
    exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    simp only [Chain16.chainWith,Chain16.array,Bool.false_eq_true,↓reduceIte,hs,combine d h a m lim xs ys,sepConj_assoc]
    exact next t tp tr ta (ts.trans hs) ct

set_option maxHeartbeats 14000000 in
theorem compress (s : State) (d : Info) (h a m : Nat) (xs ys : List (BitVec 32)) (hx : xs.length = 128) (hy : ys.length = 128) (hm : m ≤ 64) (lim : a+m < 2^32)
    (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bcb8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Inner s a m m)
    (next : ∀ t : State, t.pc = 0x21bce8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 26#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 29#5) = 176#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       ((s.sp + 240#64) ↦ₛ rows (reduced d h) a m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       ((s.sp + 240#64) ↦ₛ rows (msg d h) a m) ∗ F) post := by
  have hcode := fBatch16_hasCode
  obtain ⟨x19, x20, x21, x22, x24, x25, x26, x27, x28, x29⟩ := r
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (applyH _ d hms hmc s.sp 0x21bce8#64 a m (by omega) h lim xs ys hx hy
    (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.1,x19]
  · simp only [wp_norm,ct.2.2.1]
  · simp only [wp_norm,ct.2.2.2.1,x22]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.1,x26]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.2.1,x29]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

theorem readHash (d : Info) (h a m j : Nat) (hj : j < m) :
    ProofLib.ByteSlice.slice (rows (reduced d h) a m) (64*j+22) 16 = node d (h+1) (a+j) := by
  have hq := Chunks.at_block m (fun k => reduced d h (a+k)) (fun k _ => reducedLen _ _ _) j hj
  change Spec.SHA256.blockAt (rows (reduced d h) a m) j = reduced d h (a+j) at hq
  have ha := adrs_compress_length (d.addr 3#32 (h+1) (a+j))
  have hl := node_len d (h+1) (a+j)
  have hx := congrArg (fun b : List (BitVec 8) => (b.drop 22).take 16) hq
  simp only [Spec.SHA256.blockAt,List.drop_take,List.take_take,List.drop_drop,
    Nat.reduceSub,show min 16 42 = 16 from rfl,reduced,pairBlk,List.append_assoc] at hx
  rw [ProofLib.ByteSlice.slice,hx]
  rw [Kg16.drop_len_append _ _ 22 0 ha,List.drop_zero,← hl,List.take_left]

theorem resultBytes (sp : BitVec 64) (d : Info) (h a m j : Nat) (hj : j < m) :
    ((sp + 240#64) ↦ₛ rows (reduced d h) a m) = ((sp + BitVec.ofNat 64 (240+64*j+22)) ↦ₛ node d (h+1) (a+j)) ∗
      ((sp + 240#64) ↦ₛ (rows (reduced d h) a m).take (64*j+22)) ∗
       (((sp + 240#64) + BitVec.ofNat 64 (64*j+22+16)) ↦ₛ (rows (reduced d h) a m).drop (64*j+22+16)) := by
  rw [pointsToBytes_focus _ _ (64*j+22) 16 (by rw [lengthRows _ _ (reducedLen d h)];omega),
    readHash _ _ _ _ _ hj]
  rw [show (sp + BitVec.ofNat 64 (240+64*j+22)) = (sp + 240#64) + BitVec.ofNat 64 (64*j+22) by
    rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2]

end Reduce

end Harness.Sha2.FBatch16
