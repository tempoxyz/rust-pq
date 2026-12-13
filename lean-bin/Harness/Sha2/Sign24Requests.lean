import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Hypertree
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

/- Capacity is exhausted at all three growth sites. Keep the spent region
explicitly in J and retain the exact prefix at the fresh allocation. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem growResult (hmc : MemcpyOk) (s : State) (dst : BitVec 64) (pre : List (BitVec 8))
    (len g off : Nat) (hl : pre.length = len) (hf : off+(rnc1 len g len) ≤ 0x1000000)
    (lr : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hlr : s.readReg64 .lr = lr)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 4976#64))
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 g)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (next : ∀ (t : State) (J : SepProp), t.pc = lr → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 ((rnc1 len g len))) ∗
       ((s.sp + 4984#64) ↦₆₄ newPtr1 off) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (newPtr1 off ↦ₛ pre) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 len) g ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (len+g)) ((rnc1 len g len)-(len+g)) ∗
       HeapAt (off+(rnc1 len g len)) ∗
       stackFrameAt s.sp 112 ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4984#64) ↦₆₄ dst) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (dst ↦ₛ pre) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have big := Shake.Sign24.rnc1_h len g
  refine Harness.Sha2.Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) s (s.sp + 4976#64) dst len len g off pre hl
    (by omega) (by omega) (by omega) hf (((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F)
    lr target post hpc hrun hal hlr x0 x1 x2 x3 x4 ?_)
  · simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro t tp tr ta ts cs
  have split := memRegion_split' (b := newPtr1 off + BitVec.ofNat 64 len)
    (N := (rnc1 len g len) - len) (n := g) (k := (rnc1 len g len)-(len+g))
    (b' := newPtr1 off+BitVec.ofNat 64 (len+g)) (by omega)
    (by simp only [newPtr1,BitVec.ofNat_add,BitVec.add_assoc]) (by omega)
  refine Harness.Sha2.Sched.pre_eq ?_ (next t
    ((dst ↦ₛ pre) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off-off))
    tp tr ta ts (Signing.saved cs))
  rw [split]
  simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm

theorem beginResult (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21cba0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21cbcc#64 → t.readReg64 (.gpr 0#5) = (s.sp + 4976#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 24#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4984#64) ↦₆₄ 1#64) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4976#64) 24 ∗ F) post := by
  have hcode := sign24_hasCode
  rw [memRegion_split' (b := (s.sp + 4976#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 4984#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4984#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 4992#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4992 => ?_
  refine SepWP.exists_elim fun z4984 => ?_
  refine SepWP.exists_elim fun z4976 => ?_
  wp_sym_steps 11
  rw [sepConj_assoc,sepConj_assoc]
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals try (simp [wp_norm];done)
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem requestFors (s : State) (old inc len g : Nat)
    (step : old+inc=len) (hg : 0 < g) (gh : g < 2^32)
    (hi : inc = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cbe4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 old)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 g)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21d1f0#64 → t.readReg64 (.gpr 0#5) = (s.sp + 4976#64) →
      t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 g →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      KeepRegsV [19#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 old) ∗ F) post := by
  have hcode := sign24_hasCode
  subst inc
  have incV : BitVec.ofNat 64 old+24#64 = BitVec.ofNat 64 len := by
    rw [← step];exact (BitVec.ofNat_add ..).symm
  have gt : (0#64).ult (BitVec.ofNat 64 g) = true := by
    simp only [BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat];omega
  wp_sym_steps 6
  try rw [incV]
  try simp only [BitVec.sub_self,gt,ite_true]
  wp_sym_steps 7
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals try (simp [wp_norm];done)
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem requestHt (s : State) (old inc len g : Nat)
    (step : old+inc=len) (hg : 0 < g) (gh : g < 2^32)
     (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cc10#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 old)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 inc)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 g)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21d21c#64 → t.readReg64 (.gpr 0#5) = (s.sp + 4976#64) →
      t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 g →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      KeepRegsV [19#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 old) ∗ F) post := by
  have hcode := sign24_hasCode

  have incV : BitVec.ofNat 64 old+BitVec.ofNat 64 inc = BitVec.ofNat 64 len := by
    rw [← step];exact (BitVec.ofNat_add ..).symm
  have gt : (0#64).ult (BitVec.ofNat 64 g) = true := by
    simp only [BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat];omega
  wp_sym_steps 5
  try rw [incV]
  try simp only [BitVec.sub_self,gt,ite_true]
  wp_sym_steps 7
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals try (simp [wp_norm];done)
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign24
