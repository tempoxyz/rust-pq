import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Ensure
import Harness.Sha2.Fpk16Append
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem pushRoot (s : State) (d : Args) (hmc : MemcpyOk) (start i : Nat) (z : Block)
    (g : Good d 16) (hi : i < d.k) (ok : RootVec.Ok start 16 (16*i) z) (budget : start + 4*(16*d.k) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = (if (i+1)=d.k then 0x216bc0#64 else 0x216b8c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      ∀ b : Block, RootVec.Ok start 16 (16*(i+1)) b → Writing t d (i+1) b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Packed s.sp d start (i+1) b ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Packed s.sp d start i z ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗ F) post := by
  have split := pointsToBytes_focus (s.sp + 3064#64) (roots d d.k) (16*i) 16
    (by rw [roots_len];omega)
  rw [root_slice d d.k i hi] at split
  refine Harness.Sha2.Sched.pre_eq ?_ (ensure s d hmc start i z g hi ok budget
    (((s.sp + 3064#64) ↦ₛ roots d d.k) ∗ F) target post hpc hrun hal r ?_)
  · try frame_perm
  intro u up ur ua us b ob ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (appendRoot u d hmc start i b g hi ob budget
    (((s.sp + 3064#64) ↦ₛ (roots d d.k).take (16*i)) ∗
       (((s.sp + 3064#64) + BitVec.ofNat 64 (16*i+16)) ↦ₛ (roots d d.k).drop (16*i+16)) ∗
       F) target post up ur ua ru ?_)
  · rw [us,split];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) b
    (by rw [show 16*(i+1) = 16*i+16 by omega];exact ob) rt (ct.trans cu))
  rw [us,split];frame_perm

/-- In every iteration the vector owns a copy of the prefix of the k roots.
The stack copy remains intact on both sides of each capacity check. -/
theorem emitRoots (hmc : MemcpyOk) (d : Args) (start : Nat) (g : Good d 16) (budget : start + 4*(16*d.k) ≤ 0x1000000) (m : Nat) :
    ∀ (i : Nat) (z : Block) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + m = d.k → RootVec.Ok start 16 (16*i) z →
    s.pc = (if i=d.k then 0x216bc0#64 else 0x216b8c#64) → s.status = .Running → s.spAligned = true → Writing s d i z →
    (∀ t : State, t.pc = 0x216bc0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      ∀ b : Block, RootVec.Ok start 16 (16*d.k) b → Writing t d d.k b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Packed s.sp d start d.k b ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Packed s.sp d start i z ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗ F) post := by
  induction m with
  | zero =>
    intro i z s F target post h ok hp hr ha r next
    rw [Nat.add_zero] at h; subst i
    simp only [ite_true] at hp
    exact next s hp hr ha rfl z ok r rfl
  | succ m ih =>
    intro i z s F target post h ok hp hr ha r next
    have hi : i < d.k := by omega
    rw [ite_eq_right (by omega : i ≠ d.k)] at hp
    refine pushRoot s d hmc start i z g hi ok budget F target post hp hr ha r ?_
    intro u up ur ua us b ob ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) b u F target post (by omega) ob up ur ua ru ?_)
    · rw [us]
    · rw [us]
      intro t tp tr ta ts z' oz rt ct
      exact next t tp tr ta ts z' oz rt (ct.trans cu)

set_option maxHeartbeats 16000000 in
theorem vecStart (s : State) (d : Args) (start : Nat) (z0 z1 z2 : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b68#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x216b8c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Writing t d 0 (empty start) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 3624#64) ↦₆₄ 0#64) ∗
       ((s.sp + 3632#64) ↦₆₄ 1#64) ∗
       ((s.sp + 3640#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 3624#64) ↦₆₄ z0) ∗
       ((s.sp + 3632#64) ↦₆₄ z1) ∗
       ((s.sp + 3640#64) ↦₆₄ z2) ∗ F) post := by
  have hcode := fpk16_hasCode
  have hk := g.km
  have hp := g.kp
  have kn : BitVec.setWidth 64 (BitVec.ofNat 32 d.k) ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat,BitVec.toNat_setWidth] at this;omega
  have kn' : BitVec.ofNat 64 d.k ≠ 0#64 := by
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  wp_sym_steps 9
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,x28,empty]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem rootVector (s : State) (d : Args) (hmc : MemcpyOk) (start : Nat)
    (g : Good d 16) (budget : start + 4*(16*d.k) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b68#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x216bc0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      ∀ b : Block, RootVec.Ok start 16 (16*d.k) b → Writing t d d.k b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       Packed s.sp d start d.k b ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3624#64) 24 ∗
       HeapAt start ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 3624#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 3632#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3632#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 3640#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z3640 => ?_
  refine SepWP.exists_elim fun z3632 => ?_
  refine SepWP.exists_elim fun z3624 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (vecStart s d start z3624 z3632 z3640 g
    (((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       HeapAt start ∗
       stackFrameAt s.sp 112 ∗
       F) target post hpc hrun hal x28 x29 ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (emitRoots hmc d start g budget d.k 0 (empty start) u
    (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       F) target post (by simp) (ok_empty ..) ?_ ur ua ru ?_)
  · rw [us,Packed,show roots d 0 = [] from rfl]
    simp only [Nat.mul_zero,initial,BitVec.add_assoc,BitVec.reduceAdd]
    ac_rfl
  · rw [ite_eq_right (by have := g.kp;omega : 0 ≠ d.k)]
    exact up
  · rw [us]
    intro t tp tr ta ts b ob rt ct
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts b ob rt (ct.trans cu))
    frame_perm

end Harness.Sha2.Fpk16
