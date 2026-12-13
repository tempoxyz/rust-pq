import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Capacity
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem copyWots (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (room : data.length+32 ≤ cap) (bs : List (BitVec 8)) (bl : bs.length = 32)
    (src : BitVec 64) (hsrc : s.readReg64 (.gpr 19#5) = src) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223408#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length)
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ t : State, t.pc = 0x223418#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 26#5) = ptr → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 4904#64) off0 cap ptr off (data ++ bs) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 4904#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post := by
  have hc : cap < 2^62 := by obtain ⟨_,_,_,_,_,_,_,_⟩ := hv;omega
  rw [vmo_room _ _ _ _ _ _ room hc]
  simp only [sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]
  have hcode := sign32_hasCode
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length) src bs (by omega)
    (((s.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length+32)) (cap-(data.length+32)) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) 0x223418#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,HeapAt,BitVec.add_assoc,BitVec.reduceAdd,bl];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> exact hsrc
  · simp [wp_norm,bl]
  intro t tp tr ta ts ct _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,cv⟩ := ct
  simp only [wp_norm] at ts c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 cv
  have cx : KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t := by
    refine ⟨fun j hj => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · assumption
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts (c25.trans x25)
    (c26.trans x26) cx)
  rw [← vmo_put _ _ _ _ _ _ _ bl]
  simp only [wp_norm,HeapAt,BitVec.add_assoc,BitVec.reduceAdd];try frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 13000000 in
theorem pushWots (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+32) ≤ 0x1000000)
    (bs : List (BitVec 8)) (bl : bs.length = 32) (src : BitVec 64) (hsrc : s.readReg64 (.gpr 19#5) = src)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2233f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length)
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data.length+32) off1 ptr1 → t.pc = 0x223418#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (data ++ bs) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 4904#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (ensureWots hmc s ptr off0 cap off data hv hf
    ((src ↦ₛ bs) ∗ F) target post hpc hrun hal x25 x26 ?_)
  · simp only [sepConj_assoc]
  intro u cap1 ptr1 off1 hv1 room up ur ua us u25 u26 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (copyWots hmc u ptr1 off0 cap1 off1 data hv1 room bs bl src
    (by rw [(ku.1 19#5 (by decide))];exact hsrc) F target post up ur ua u25 u26 ?_)
  · rw [us]
  intro t tp tr ta ts tl tm kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 (vio_put _ _ _ _ _ hv1 room) tp tr ta
    (ts.trans us) tl tm ((KeepRegsV.mono (by decide) ku).trans kt))
  rw [us]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem copyPath (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (room : data.length+32 ≤ cap) (bs : List (BitVec 8)) (bl : bs.length = 32)
    (src : BitVec 64) (hsrc : (s.sp + 616#64) = src) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223494#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length)
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ t : State, t.pc = 0x2234a4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 26#5) = ptr → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 4904#64) off0 cap ptr off (data ++ bs) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 4904#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post := by
  have hc : cap < 2^62 := by obtain ⟨_,_,_,_,_,_,_,_⟩ := hv;omega
  rw [vmo_room _ _ _ _ _ _ room hc]
  simp only [sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]
  have hcode := sign32_hasCode
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length) src bs (by omega)
    (((s.sp + 4904#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 4912#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length+32)) (cap-(data.length+32)) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) 0x2234a4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,HeapAt,BitVec.add_assoc,BitVec.reduceAdd,bl];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> exact hsrc
  · simp [wp_norm,bl]
  intro t tp tr ta ts ct _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,cv⟩ := ct
  simp only [wp_norm] at ts c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 cv
  have cx : KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t := by
    refine ⟨fun j hj => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · assumption
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts (c25.trans x25)
    (c26.trans x26) cx)
  rw [← vmo_put _ _ _ _ _ _ _ bl]
  simp only [wp_norm,HeapAt,BitVec.add_assoc,BitVec.reduceAdd];try frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 13000000 in
theorem pushPath (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+32) ≤ 0x1000000)
    (bs : List (BitVec 8)) (bl : bs.length = 32) (src : BitVec 64) (hsrc : (s.sp + 616#64) = src)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223484#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length)
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data.length+32) off1 ptr1 → t.pc = 0x2234a4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (data ++ bs) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 4904#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       (src ↦ₛ bs) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (ensurePath hmc s ptr off0 cap off data hv hf
    ((src ↦ₛ bs) ∗ F) target post hpc hrun hal x25 x26 ?_)
  · simp only [sepConj_assoc]
  intro u cap1 ptr1 off1 hv1 room up ur ua us u25 u26 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (copyPath hmc u ptr1 off0 cap1 off1 data hv1 room bs bl src
    (by rw [us];exact hsrc) F target post up ur ua u25 u26 ?_)
  · rw [us]
  intro t tp tr ta ts tl tm kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 (vio_put _ _ _ _ _ hv1 room) tp tr ta
    (ts.trans us) tl tm ((KeepRegsV.mono (by decide) ku).trans kt))
  rw [us]

end Harness.Sha2.Sign32
