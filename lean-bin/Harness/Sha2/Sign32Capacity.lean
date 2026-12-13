import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Reserve
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

theorem reserveMore (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+32) ≤ 0x1000000) (full : data.length = cap)
    (F : SepProp) (lr target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = lr)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 4904#64))
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 data.length)
    (x2 : s.readReg64 (.gpr 2#5) = 32#64)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (next : ∀ (u : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 data.length off1 ptr1 → data.length+32 ≤ cap1 →
      u.pc = lr → u.status = .Running → u.spAligned = true → u.sp = s.sp → CalleeSavedPreserved s u →
      SepWP Harness.Text.textProg target u
      (VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 data ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 4904#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  obtain ⟨ok,vi,room⟩ := vio_grow off0 cap off ptr (full ▸ hv) (by omega)
  have big : cap < 2^28 := by omega
  have offhi : off < 2^32 := by omega
  rw [full] at x1
  unfold VMo
  rw [full,Nat.sub_self,memRegion_zero,emp_sepConj]
  refine Harness.Sha2.Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) s (s.sp + 4904#64) ptr cap cap 32 off data full
    big (by omega) offhi ok (memRegion (newPtr1 off0) (off - off0 - cap) ∗ F)
    lr target post hpc hrun hal hlr x0 x1 x2 x3 x4 ?_)
  · frame_perm
  intro u up ur ua us cu
  refine SepWP.weaken_pre ?_ (next u _ _ _ (by rw [full];exact vi) (by rw [full];exact room) up ur ua us cu)
  refine Entails.trans (Entails.of_eq ?_) (vmo_grow (s.sp + 4904#64) ptr off0 cap off data full (full ▸ hv) _)
  frame_perm

theorem roomWots (s : State) (cap len : Nat)
    (hc : cap < 2^62) (hl : len ≤ cap)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2233f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = (if len+32 ≤ cap then 0x223408#64 else 0x223430#64) → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ F) post := by
  have hcode := sign32_hasCode
  have hsub := sub_ofNat' cap len hl (by omega)
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_
  · simp only [wp_norm,hsub]
    by_cases room : len+32 ≤ cap
    · rw [ite_eq_left room]
      simp [ule31_false (cap-len) (by omega) (by omega)]
    · have full : cap-len ≤ 31 := by omega
      rw [ite_eq_right room]
      simp [BitVec.ule,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : cap-len < 2^64),full]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

theorem resumeWots (s : State) (len : Nat) (ptr : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22344c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x223408#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = ptr → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗ F) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem ensureWots (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+32) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2233f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length)
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 data.length off1 ptr1 → data.length+32 ≤ cap1 → t.pc = 0x223408#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 4904#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post := by
  have ht : cap < 2^62 := by have h := hv.2.2.2.1;omega
  refine Harness.Sha2.Sched.pre_eq ?_ (roomWots s cap data.length ht hv.1
    (((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) (cap-data.length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗ F) target post hpc hrun hal x25 ?_)
  · simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro v vp vr va vs kv
  have y : v.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length := ((kv.1 25#5 (by decide)).trans x25)
  by_cases room : data.length+32 ≤ cap
  · rw [ite_eq_left room] at vp
    refine Harness.Sha2.Sched.pre_eq ?_ (next v cap ptr off hv room vp vr va vs y ((kv.1 26#5 (by decide)).trans x26)
      (KeepRegsV.mono (by decide) kv))
    simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  rw [ite_eq_right room] at vp
  have full := vio_full _ _ _ _ _ hv (by omega)
  have hcode := sign32_hasCode
  rw [← vs]
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (reserveMore hmc _ ptr off0 cap off data hv hf full
    (((v.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) 0x22344c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [VMo,wp_norm,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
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
  have ku : KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s u :=
    (KeepRegsV.mono (by decide) kv).trans (KeepRegsV.mono (by decide) (Signing.saved cx))
  refine Harness.Sha2.Sched.pre_eq ?_ (resumeWots u data.length ptr1
    (stackFrameAt v.sp 112 ∗
       ((v.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
       (ptr1 ↦ₛ data) ∗
       memRegion (ptr1 + BitVec.ofNat 64 data.length) (cap1-data.length) ∗
       memRegion (newPtr1 off0) (off1-off0-cap1) ∗
       HeapAt off1 ∗ F) target post up ur ua ?_)
  · simp only [us,VMo,wp_norm,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro t tp tr ta ts y1 y2 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 h1 room1 tp tr ta (ts.trans (us.trans vs)) y1 y2 (ku.trans kt))
  simp only [us,vs,VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm

theorem roomPath (s : State) (cap len : Nat)
    (hc : cap < 2^62) (hl : len ≤ cap)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223484#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = (if len+32 ≤ cap then 0x223494#64 else 0x2234bc#64) → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ F) post := by
  have hcode := sign32_hasCode
  have hsub := sub_ofNat' cap len hl (by omega)
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_
  · simp only [wp_norm,hsub]
    by_cases room : len+32 ≤ cap
    · rw [ite_eq_left room]
      simp [ule31_false (cap-len) (by omega) (by omega)]
    · have full : cap-len ≤ 31 := by omega
      rw [ite_eq_right room]
      simp [BitVec.ule,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : cap-len < 2^64),full]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

theorem resumePath (s : State) (len : Nat) (ptr : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2234d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x223494#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = ptr → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗ F) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem ensurePath (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+32) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223484#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length)
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 data.length off1 ptr1 → data.length+32 ≤ cap1 → t.pc = 0x223494#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 4904#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post := by
  have ht : cap < 2^62 := by have h := hv.2.2.2.1;omega
  refine Harness.Sha2.Sched.pre_eq ?_ (roomPath s cap data.length ht hv.1
    (((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) (cap-data.length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗ F) target post hpc hrun hal x25 ?_)
  · simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro v vp vr va vs kv
  have y : v.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length := ((kv.1 25#5 (by decide)).trans x25)
  by_cases room : data.length+32 ≤ cap
  · rw [ite_eq_left room] at vp
    refine Harness.Sha2.Sched.pre_eq ?_ (next v cap ptr off hv room vp vr va vs y ((kv.1 26#5 (by decide)).trans x26)
      (KeepRegsV.mono (by decide) kv))
    simp only [VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  rw [ite_eq_right room] at vp
  have full := vio_full _ _ _ _ _ hv (by omega)
  have hcode := sign32_hasCode
  rw [← vs]
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (reserveMore hmc _ ptr off0 cap off data hv hf full
    (((v.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) 0x2234d8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [VMo,wp_norm,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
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
  have ku : KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s u :=
    (KeepRegsV.mono (by decide) kv).trans (KeepRegsV.mono (by decide) (Signing.saved cx))
  refine Harness.Sha2.Sched.pre_eq ?_ (resumePath u data.length ptr1
    (stackFrameAt v.sp 112 ∗
       ((v.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
       (ptr1 ↦ₛ data) ∗
       memRegion (ptr1 + BitVec.ofNat 64 data.length) (cap1-data.length) ∗
       memRegion (newPtr1 off0) (off1-off0-cap1) ∗
       HeapAt off1 ∗ F) target post up ur ua ?_)
  · simp only [us,VMo,wp_norm,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro t tp tr ta ts y1 y2 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 h1 room1 tp tr ta (ts.trans (us.trans vs)) y1 y2 (ku.trans kt))
  simp only [us,vs,VMo,BitVec.add_assoc,BitVec.reduceAdd];frame_perm

end Harness.Sha2.Sign32
