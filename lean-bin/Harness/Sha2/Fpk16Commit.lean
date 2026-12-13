import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Emit
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks16Body
import Harness.Sha2.Thash16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxHeartbeats 18000000 in
theorem rootArgs (s : State) (d : Args) (z : Block) (z3648 : BitVec 64) (z3656 z3660 z3664 z3668 z3672 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216bc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x219f40#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x2173e0#64 →
      t.readReg64 (.gpr 0#5) = d.out →
      t.readReg64 (.gpr 1#5) = d.ctx →
      t.readReg64 (.gpr 2#5) = (s.sp + 3648#64) →
      t.readReg64 (.gpr 3#5) = z.ptr →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16*d.k) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 3648#64) ↦₆₄ d.tree) ∗
       ((s.sp + 3656#64) ↦₃₂ d.layer) ∗
       ((s.sp + 3660#64) ↦₃₂ 4#32) ∗
       ((s.sp + 3664#64) ↦₃₂ d.kp) ∗
       ((s.sp + 3668#64) ↦₃₂ 0#32) ∗
       ((s.sp + 3672#64) ↦₃₂ 0#32) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 3648#64) ↦₆₄ z3648) ∗
       ((s.sp + 3656#64) ↦₃₂ z3656) ∗
       ((s.sp + 3660#64) ↦₃₂ z3660) ∗
       ((s.sp + 3664#64) ↦₃₂ z3664) ∗
       ((s.sp + 3668#64) ↦₃₂ z3668) ∗
       ((s.sp + 3672#64) ↦₃₂ z3672) ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨x19, x20, x28, x21⟩ := r
  wp_sym_steps 17
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals simp only [wp_norm] <;> first | assumption | rfl

set_option maxHeartbeats 16000000 in
theorem issue (s : State) (d : Args) (z : Block)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216bc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x219f40#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x2173e0#64 →
      t.readReg64 (.gpr 0#5) = d.out →
      t.readReg64 (.gpr 1#5) = d.ctx →
      t.readReg64 (.gpr 2#5) = (s.sp + 3648#64) →
      t.readReg64 (.gpr 3#5) = z.ptr →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16*d.k) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       Ad (s.sp + 3648#64) d.layer d.tree 4#32 d.kp 0#32 0#32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       memRegion (s.sp + 3648#64) 28 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 3648#64)) (N := 28) (n := 8) (k := 20)
      (b' := (s.sp + 3656#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3656#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 3660#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3660#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 3664#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3664#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 3668#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3668#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 3672#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z3672 => ?_
  refine SepWP.exists_elim fun z3668 => ?_
  refine SepWP.exists_elim fun z3664 => ?_
  refine SepWP.exists_elim fun z3660 => ?_
  refine SepWP.exists_elim fun z3656 => ?_
  refine SepWP.exists_elim fun z3648 => ?_
  simp only [sepConj_assoc]
  refine rootArgs s d z z3648 z3656 z3660 z3664 z3668 z3672 F target post hpc hrun hal r ?_
  intro t tp tr ta ts tl t0 t1 t2 t3 t4 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts tl t0 t1 t2 t3 t4 ct)
  simp only [Ad,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 16000000 in
theorem callRootHash (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (z : Block) (sp : BitVec 64)
    (g : Good d 16) (fit : z.top+16*d.k+2092 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219f40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hs : s.sp = sp) (lr : s.readReg64 .lr = 0x2173e0#64)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = d.ctx)
    (x2 : s.readReg64 (.gpr 2#5) = (sp + 3648#64))
    (x3 : s.readReg64 (.gpr 3#5) = z.ptr)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16*d.k))
    (next : ∀ t : State, t.pc = 0x2173e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.out ↦ₛ result d) ∗
       Ad (sp + 3648#64) d.layer d.tree 4#32 d.kp 0#32 0#32 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt sp 864 ∗
       Buf.spent z.top (16*d.k+1068) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion d.out 16 ∗
       Ad (sp + 3648#64) d.layer d.tree 4#32 d.kp 0#32 0#32 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       HeapAt z.top ∗
       stackFrameAt sp 864 ∗ F) post := by
  have hk := g.kp
  refine SepWP.call_subroutine_frame (Thash16.thash_ok hms hmc)
    (x := (d.out,d.ctx,(sp + 3648#64),z.ptr,d.layer,d.tree,4#32,d.kp,0#32,0#32,
      seedSt d.pk,roots d d.k,z.top)) (F := F) hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Thash16.thashSpec]
    rw [sepConj_assoc,satisfies_pure_sepConj,hs,roots_len]
    refine ⟨⟨x0,x1,x2,x3,x4,seedSt_length d.pk,by omega,fit⟩,by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Thash16.thashSpec,satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Thash16.thashSpec,satisfies_pure_sepConj] at h
    exact h.1
  intro t tp tr ts ct
  have ta : t.spAligned = true := by unfold State.spAligned;rw [ts];exact hal
  simp only [Thash16.thashSpec,hs,roots_len,sepConj_assoc]
  simp only [result,Args.rootAddress,adc,sepConj_assoc] at next ⊢
  exact next t tp tr ta ts (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 24000000 in
theorem rootHash (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (z : Block)
    (g : Good d 16) (fit : z.top+16*d.k+2092 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216bc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x2173e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       (d.out ↦ₛ result d) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt s.sp 864 ∗
       Buf.spent z.top (16*d.k+1068) ∗
       memRegion (s.sp + 3648#64) 28 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       memRegion (s.sp + 3648#64) 28 ∗
       memRegion d.out 16 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt s.sp 864 ∗
       HeapAt z.top ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (issue s d z
    (memRegion d.out 16 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt s.sp 864 ∗
       HeapAt z.top ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (callRootHash u d hms hmc z s.sp g fit
    ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3632#64) ↦₆₄ z.ptr) ∗
       F) target post up ur ua us ul u0 u1 u2 u3 u4 ?_)
  · frame_perm
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) (ct.trans cu))
  rw [memRegion_split' (b := (s.sp + 3648#64)) (N := 28) (n := 8) (k := 20)
      (b' := (s.sp + 3656#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3656#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 3660#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3660#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 3664#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3664#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 3668#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3668#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 3672#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  have he : Ad (s.sp + 3648#64) d.layer d.tree 4#32 d.kp 0#32 0#32 = ((s.sp + 3648#64) ↦₆₄ d.tree) ∗
       ((s.sp + 3656#64) ↦₃₂ d.layer) ∗
       ((s.sp + 3660#64) ↦₃₂ 4#32) ∗
       ((s.sp + 3664#64) ↦₃₂ d.kp) ∗
       ((s.sp + 3668#64) ↦₃₂ 0#32) ∗
       ((s.sp + 3672#64) ↦₃₂ 0#32) := by
    simp only [Ad,BitVec.add_assoc,BitVec.reduceAdd]
  rw [he]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 3648#64) (d.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 3656#64) (d.layer)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 3660#64) (4#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 3664#64) (d.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 3668#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 3672#64) (0#32)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk16
