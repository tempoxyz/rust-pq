import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Emit
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks24Body
import Harness.Sha2.Thash24Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks24
arm64_proof_prelude

set_option maxHeartbeats 18000000 in
theorem rootArgs (s : State) (d : Args) (z : Block) (z4240 : BitVec 64) (z4248 z4252 z4256 z4260 z4264 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e13c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x22160c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21e270#64 →
      t.readReg64 (.gpr 0#5) = d.out →
      t.readReg64 (.gpr 1#5) = d.ctx →
      t.readReg64 (.gpr 2#5) = (s.sp + 4240#64) →
      t.readReg64 (.gpr 3#5) = z.ptr →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (24*d.k) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 4240#64) ↦₆₄ d.tree) ∗
       ((s.sp + 4248#64) ↦₃₂ d.layer) ∗
       ((s.sp + 4252#64) ↦₃₂ 4#32) ∗
       ((s.sp + 4256#64) ↦₃₂ d.kp) ∗
       ((s.sp + 4260#64) ↦₃₂ 0#32) ∗
       ((s.sp + 4264#64) ↦₃₂ 0#32) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       ((s.sp + 4240#64) ↦₆₄ z4240) ∗
       ((s.sp + 4248#64) ↦₃₂ z4248) ∗
       ((s.sp + 4252#64) ↦₃₂ z4252) ∗
       ((s.sp + 4256#64) ↦₃₂ z4256) ∗
       ((s.sp + 4260#64) ↦₃₂ z4260) ∗
       ((s.sp + 4264#64) ↦₃₂ z4264) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x28, x22, x23, x21⟩ := r
  wp_sym_steps 19
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals simp only [wp_norm] <;> first | assumption | rfl

set_option maxHeartbeats 16000000 in
theorem issue (s : State) (d : Args) (z : Block)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e13c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x22160c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21e270#64 →
      t.readReg64 (.gpr 0#5) = d.out →
      t.readReg64 (.gpr 1#5) = d.ctx →
      t.readReg64 (.gpr 2#5) = (s.sp + 4240#64) →
      t.readReg64 (.gpr 3#5) = z.ptr →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (24*d.k) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       Ad (s.sp + 4240#64) d.layer d.tree 4#32 d.kp 0#32 0#32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       memRegion (s.sp + 4240#64) 28 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 4240#64)) (N := 28) (n := 8) (k := 20)
      (b' := (s.sp + 4248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4248#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 4252#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4252#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 4256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4256#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 4260#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4260#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 4264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4264 => ?_
  refine SepWP.exists_elim fun z4260 => ?_
  refine SepWP.exists_elim fun z4256 => ?_
  refine SepWP.exists_elim fun z4252 => ?_
  refine SepWP.exists_elim fun z4248 => ?_
  refine SepWP.exists_elim fun z4240 => ?_
  simp only [sepConj_assoc]
  refine rootArgs s d z z4240 z4248 z4252 z4256 z4260 z4264 F target post hpc hrun hal r ?_
  intro t tp tr ta ts tl t0 t1 t2 t3 t4 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts tl t0 t1 t2 t3 t4 ct)
  simp only [Ad,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 16000000 in
theorem callRootHash (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (z : Block) (sp : BitVec 64)
    (g : Good d 24) (fit : z.top+24*d.k+2092 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22160c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hs : s.sp = sp) (lr : s.readReg64 .lr = 0x21e270#64)
    (x0 : s.readReg64 (.gpr 0#5) = d.out)
    (x1 : s.readReg64 (.gpr 1#5) = d.ctx)
    (x2 : s.readReg64 (.gpr 2#5) = (sp + 4240#64))
    (x3 : s.readReg64 (.gpr 3#5) = z.ptr)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (24*d.k))
    (next : ∀ t : State, t.pc = 0x21e270#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.out ↦ₛ result d) ∗
       Ad (sp + 4240#64) d.layer d.tree 4#32 d.kp 0#32 0#32 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt sp 1824 ∗
       Buf.spent z.top (24*d.k+1068) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion d.out 24 ∗
       Ad (sp + 4240#64) d.layer d.tree 4#32 d.kp 0#32 0#32 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       HeapAt z.top ∗
       stackFrameAt sp 1824 ∗ F) post := by
  have hk := g.kp
  refine SepWP.call_subroutine_frame (Thash24.thash_ok hms hmc)
    (x := (d.out,d.ctx,(sp + 4240#64),z.ptr,d.layer,d.tree,4#32,d.kp,0#32,0#32,
      seedSt512 d.pk,roots d d.k,z.top)) (F := F) hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Thash24.thashSpec]
    rw [sepConj_assoc,satisfies_pure_sepConj,hs,roots_len]
    refine ⟨⟨x0,x1,x2,x3,x4,seedSt512_length d.pk,by omega,fit⟩,by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Thash24.thashSpec,satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Thash24.thashSpec,satisfies_pure_sepConj] at h
    exact h.1
  intro t tp tr ts ct
  have ta : t.spAligned = true := by unfold State.spAligned;rw [ts];exact hal
  simp only [Thash24.thashSpec,hs,roots_len,sepConj_assoc]
  simp only [result,Args.rootAddress,adc,sepConj_assoc] at next ⊢
  exact next t tp tr ta ts (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 24000000 in
theorem rootHash (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (z : Block)
    (g : Good d 24) (fit : z.top+24*d.k+2092 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e13c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x21e270#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       (d.out ↦ₛ result d) ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt s.sp 1824 ∗
       Buf.spent z.top (24*d.k+1068) ∗
       memRegion (s.sp + 4240#64) 28 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       memRegion (s.sp + 4240#64) 28 ∗
       memRegion d.out 24 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt s.sp 1824 ∗
       HeapAt z.top ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (issue s d z
    (memRegion d.out 24 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       (z.ptr ↦ₛ roots d d.k) ∗
       stackFrameAt s.sp 1824 ∗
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
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3608#64) ↦₆₄ z.ptr) ∗
       F) target post up ur ua us ul u0 u1 u2 u3 u4 ?_)
  · frame_perm
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) (ct.trans cu))
  rw [memRegion_split' (b := (s.sp + 4240#64)) (N := 28) (n := 8) (k := 20)
      (b' := (s.sp + 4248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4248#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 4252#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4252#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 4256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4256#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 4260#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4260#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 4264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  have he : Ad (s.sp + 4240#64) d.layer d.tree 4#32 d.kp 0#32 0#32 = ((s.sp + 4240#64) ↦₆₄ d.tree) ∗
       ((s.sp + 4248#64) ↦₃₂ d.layer) ∗
       ((s.sp + 4252#64) ↦₃₂ 4#32) ∗
       ((s.sp + 4256#64) ↦₃₂ d.kp) ∗
       ((s.sp + 4260#64) ↦₃₂ 0#32) ∗
       ((s.sp + 4264#64) ↦₃₂ 0#32) := by
    simp only [Ad,BitVec.add_assoc,BitVec.reduceAdd]
  rw [he]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4240#64) (d.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 4248#64) (d.layer)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 4252#64) (4#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 4256#64) (d.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 4260#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 4264#64) (0#32)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk24
