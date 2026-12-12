import Harness.Sha2.Xmss32Prepare
import Harness.Sha2.Xmss32Finish
import Harness.Sha2.Sha512FromBase
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.C512
arm64_proof_prelude

theorem packed (sp : BitVec 64) (ac l r : List (BitVec 8)) (ha : ac.length = 22)
    (hl : l.length = 32) (hr : r.length = 32) :
    ((sp + 32#64) ↦ₛ pairBlk (ac) l r) =
       ((sp + 32#64) ↦ₛ ac) ∗ ((sp + 54#64) ↦ₛ l) ∗ ((sp + 86#64) ↦ₛ r) ∗
       ((sp + 118#64) ↦₈ 0x80#8) ∗ ((sp + 119#64) ↦ₛ List.replicate 39 0#8) ∗
       ((sp + 158#64) ↦₁₆ 0xb006#16) := by
  rw [pointsTo16_eq_pointsToBytes,show unpack16 0xb006#16 =
    [0x06#8, 0xb0#8] from rfl]
  simp only [pairBlk,pointsToBytes_append,List.length_append,ha,hl,hr,List.length_singleton,
    List.length_replicate,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd,
    Nat.reduceAdd,sepConj_assoc]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem pair (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (out seed : BitVec 64)
    (layer : BitVec 32) (tree : BitVec 64) (h i : BitVec 32)
    (st : List (BitVec 64)) (l r : List (BitVec 8))
    (hs : st.length = 8) (hl : l.length = 32) (hr : r.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227144#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (x20 : s.readReg64 (.gpr 20#5) = seed)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 layer)
    (x23 : s.readReg64 (.gpr 23#5) = tree)
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 32#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 h)
    (next : ∀ sf : State, sf.pc = 0x2273b4#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → KeepRegs [27#5,28#5] s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ truncH (Spec.SHA512.compress st (pairBlk (adc layer tree 2#32 0#32 h i) l r))) ∗ (seed ↦ₛ enc64 st) ∗ Tables ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗
         memRegion s.sp 32 ∗
       memRegion (s.sp + 32#64) 128 ∗
       memRegion (s.sp + 160#64) 64 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 32 ∗
       memRegion (s.sp + 32#64) 22 ∗
       ((s.sp + 54#64) ↦ₛ l) ∗
       ((s.sp + 86#64) ↦ₛ r) ∗
       memRegion (s.sp + 118#64) 42 ∗
       memRegion (s.sp + 160#64) 64 ∗ memRegion out 32 ∗
       (seed ↦ₛ enc64 st) ∗ Tables ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post := by
  have hcode := xmss_hasCode
  have ha : (adc layer tree 2#32 0#32 h i).length = 22 := adc_length _ _ _ _ _ _
  have len := pairBlk_length _ _ _ ha hl hr
  rw [memRegion_split' (b := s.sp + 118#64) (N := 42) (n := 1) (k := 41) (b' := s.sp + 119#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 119#64) (N := 41) (n := 39) (k := 2) (b' := s.sp + 158#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 119#64) 0#8 39 (by decide)
    (memRegion (s.sp + 32#64) 22 ∗
       memRegion (s.sp + 118#64) 1 ∗
       memRegion (s.sp + 158#64) 2 ∗
       Tables ∗ ((s.sp + 54#64) ↦ₛ l) ∗ ((s.sp + 86#64) ↦ₛ r) ∗
       memRegion s.sp 32 ∗
       memRegion (s.sp + 160#64) 64 ∗
       (seed ↦ₛ enc64 st) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       memRegion out 32 ∗ F) 0x227154#64 _ _ ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t pt rt at' st' cs _
  obtain ⟨a19,a20,a21,_,a23,a24,a25,a26,a27,a28,fp,vs⟩ := cs
  simp only [wp_norm] at st' a19 a20 a21 a23 a24 a25 a26 a27 a28 fp vs
  rw [x19] at a19; rw [x20] at a20; rw [x21] at a21; rw [x23] at a23
  rw [x24] at a24; rw [x25] at a25; rw [x26] at a26
  have keepT : KeepRegs [27#5,28#5] s t := by
    refine ⟨?_,fp,vs⟩
    intro j hj; simp at hj; rcases hj with rfl | rfl <;> assumption
  refine Harness.Sha2.Sched.pre_eq ?_ (prepare t seed layer tree h i
    (((s.sp + 54#64) ↦ₛ l) ∗ ((s.sp + 86#64) ↦ₛ r) ∗ ((s.sp + 119#64) ↦ₛ List.replicate 39 0#8) ∗
       memRegion s.sp 32 ∗
       memRegion (s.sp + 160#64) 64 ∗
       (seed ↦ₛ enc64 st) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       memRegion out 32 ∗ F) _ _ pt rt at' a20 a21 a23
    (by rw [a24,st']) a25 a26 ?_)
  · rw [st']; frame_perm
  intro u pu ru au su lr d0 d1 d2 d3 d4 ku
  have su0 := su.trans st'
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_c512 (c512_ok hms hmc) u
    (s.sp + 160#64) seed (s.sp + 32#64) st (pairBlk (adc layer tree 2#32 0#32 h i) l r) 0
    (by omega) (by omega) hs (memRegion out 32 ∗ memRegion s.sp 32 ∗ Tables ∗ F)
    0x227268#64 _ _ pu ru au lr (by rw [d0,st']) d1 (by rw [d2,st']) (by rw [d3,len]) d4 ?_)
  · rw [packed _ _ _ _ ha hl hr,st',su0]; frame_perm
  intro v pv rv av sv cv
  have sv0 := sv.trans su0
  refine SepWP.weaken_pre ?_ (finish v out (Spec.SHA512.compress st (pairBlk (adc layer tree 2#32 0#32 h i) l r)) (SF.compress_length _ _)
    ((seed ↦ₛ enc64 st) ∗ Tables ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ memRegion (s.sp + 32#64) 128 ∗ F)
    _ _ pv rv av (by rw [cv.1,ku.1 _ (by decide),a19]) ?_)
  · rw [sv0,su0,List.drop_zero,List.take_of_length_le (by omega : (pairBlk (adc layer tree 2#32 0#32 h i) l r).length ≤ 128)]
    sep_frame_apply Harness.Alloc.entails_frame_left
      (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 32#64)) len)
    exact Entails.of_eq (by simp only [Tables]; frame_perm)
  intro w pw rw' aw sw kw
  have kv : KeepRegs [27#5,28#5] u v := KeepRegs.of_calleeSaved (by decide) cv
  refine Harness.Sha2.Sched.pre_eq ?_ (next w pw rw' aw (sw.trans sv0)
    (keepT.trans ((KeepRegs.mono (by decide) ku).trans (kv.trans (KeepRegs.mono (by decide) kw)))))
  rw [sv0]
  unfold truncH
  frame_perm

end Harness.Sha2.Xmss32
