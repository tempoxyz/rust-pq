import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Reserve
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignRegs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

theorem reloadSecret (s : State) (ptr : BitVec 64) (len : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d190#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21cfa4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = ptr → KeepRegsV [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t → SepWP Harness.Text.textProg target t
      (((s.sp + 672#64) ↦₆₄ ptr) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 672#64) ↦₆₄ ptr) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem ensureSecret (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+24) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cf90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 data.length off1 ptr1 → data.length+24 ≤ cap1 → t.pc = 0x21cfa4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = ptr1 → KeepRegsV [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 664#64) off0 cap1 ptr1 off1 data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 664#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post := by
  have ht : cap < 2^62 := by have h := hv.2.2.2.1;omega
  refine Harness.Sha2.Sched.pre_eq ?_ (checkSecret s cap data.length ht hv.1
    (((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 672#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) (cap-data.length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗ F) target post hpc hrun hal ?_)
  · simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro v vp vr va vs kv
  have y : v.readReg64 (.gpr 20#5) = ptr := ((kv.1 20#5 (by decide)).trans x20)
  by_cases room : data.length+24 ≤ cap
  · rw [ite_eq_left room] at vp
    refine Harness.Sha2.Sched.pre_eq ?_ (next v cap ptr off hv room vp vr va vs y
      (KeepRegsV.mono (by decide) kv))
    simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  rw [ite_eq_right room] at vp
  have full := vio_full _ _ _ _ _ hv (by omega)
  have hcode := sign24_hasCode
  rw [← vs]
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (reserve hmc _ ptr off0 cap off data hv hf full
    (((v.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((v.sp + 128#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) 0x21d190#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [VMo,wp_norm];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,vr]
  · unfold State.spAligned at *;simpa [wp_norm] using va
  · simp [wp_norm]
  · simp [wp_norm,vs]
  · simp [wp_norm,full]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro u cap1 ptr1 off1 h1 room1 up ur ua us cu
  simp only [wp_norm] at us
  have cx : CalleeSavedPreserved v u := by simpa only [CalleeSavedPreserved,wp_norm] using cu
  have ku : KeepRegsV [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s u :=
    (KeepRegsV.mono (by decide) kv).trans (KeepRegsV.mono (by decide) (Signing.saved cx))
  refine Harness.Sha2.Sched.pre_eq ?_ (reloadSecret u ptr1 data.length
    (stackFrameAt v.sp 112 ∗
       ((v.sp + 664#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
       (ptr1 ↦ₛ data) ∗
       memRegion (ptr1 + BitVec.ofNat 64 data.length) (cap1-data.length) ∗
       memRegion (newPtr1 off0) (off1-off0-cap1) ∗
       HeapAt off1 ∗ F) target post up ur ua ?_)
  · simp only [us,VMo,wp_norm];frame_perm
  intro t tp tr ta ts y1 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 h1 room1 tp tr ta (ts.trans (us.trans vs)) y1 (ku.trans kt))
  simp only [us,vs,VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm

theorem reloadNode (s : State)  (len : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d154#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21d10c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 len → KeepRegsV [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t → SepWP Harness.Text.textProg target t
      (((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem ensureNode (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+24) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d0fc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 data.length off1 ptr1 → data.length+24 ≤ cap1 → t.pc = 0x21d10c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length → KeepRegsV [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 664#64) off0 cap1 ptr1 off1 data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 664#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post := by
  have ht : cap < 2^62 := by have h := hv.2.2.2.1;omega
  refine Harness.Sha2.Sched.pre_eq ?_ (checkNode s cap data.length ht hv.1
    (((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 672#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) (cap-data.length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗ F) target post hpc hrun hal x23 ?_)
  · simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro v vp vr va vs kv
  have y : v.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length := ((kv.1 23#5 (by decide)).trans x23)
  by_cases room : data.length+24 ≤ cap
  · rw [ite_eq_left room] at vp
    refine Harness.Sha2.Sched.pre_eq ?_ (next v cap ptr off hv room vp vr va vs y
      (KeepRegsV.mono (by decide) kv))
    simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  rw [ite_eq_right room] at vp
  have full := vio_full _ _ _ _ _ hv (by omega)
  have hcode := sign24_hasCode
  rw [← vs]
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (reserve hmc _ ptr off0 cap off data hv hf full
    (((v.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) 0x21d154#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [VMo,wp_norm];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,vr]
  · unfold State.spAligned at *;simpa [wp_norm] using va
  · simp [wp_norm]
  · simp [wp_norm,vs]
  · simp [wp_norm,full]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro u cap1 ptr1 off1 h1 room1 up ur ua us cu
  simp only [wp_norm] at us
  have cx : CalleeSavedPreserved v u := by simpa only [CalleeSavedPreserved,wp_norm] using cu
  have ku : KeepRegsV [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s u :=
    (KeepRegsV.mono (by decide) kv).trans (KeepRegsV.mono (by decide) (Signing.saved cx))
  refine Harness.Sha2.Sched.pre_eq ?_ (reloadNode u data.length
    (stackFrameAt v.sp 112 ∗
       ((v.sp + 664#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
       ((v.sp + 672#64) ↦₆₄ ptr1) ∗
       (ptr1 ↦ₛ data) ∗
       memRegion (ptr1 + BitVec.ofNat 64 data.length) (cap1-data.length) ∗
       memRegion (newPtr1 off0) (off1-off0-cap1) ∗
       HeapAt off1 ∗ F) target post up ur ua ?_)
  · simp only [us,VMo,wp_norm];frame_perm
  intro t tp tr ta ts y1 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 h1 room1 tp tr ta (ts.trans (us.trans vs)) y1 (ku.trans kt))
  simp only [us,vs,VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm

end Harness.Sha2.Sign24
