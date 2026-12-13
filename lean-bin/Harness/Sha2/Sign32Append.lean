import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Deliver
import Harness.Sha2.Sign32Ensure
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
set_option maxHeartbeats 24000000 in
theorem appendSecret (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+32) ≤ 0x1000000)
    (v r : Spec.SHA256.State) (aa : BitVec 64)
    (bs : List (BitVec 8)) (eq : bs = [((r.1 + v.1)).extractLsb' 24 8, ((r.1 + v.1)).extractLsb' 16 8, ((r.1 + v.1)).extractLsb' 8 8, ((r.1 + v.1)).extractLsb' 0 8,
      ((r.2.1 + v.2.1)).extractLsb' 24 8, ((r.2.1 + v.2.1)).extractLsb' 16 8, ((r.2.1 + v.2.1)).extractLsb' 8 8, ((r.2.1 + v.2.1)).extractLsb' 0 8,
      ((r.2.2.1 + v.2.2.1)).extractLsb' 24 8, ((r.2.2.1 + v.2.2.1)).extractLsb' 16 8, ((r.2.2.1 + v.2.2.1)).extractLsb' 8 8, ((r.2.2.1 + v.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 24 8, ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 16 8, ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 8 8, ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 0 8])
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223b88#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (ptrR : s.readReg64 (.gpr 23#5) = ptr)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 r.1)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.1)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 r.2.2.1)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 r.2.2.2.1)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 r.2.2.2.2.1)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 r.2.2.2.2.2.1)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.1)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.2)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data.length+32) off1 ptr1 → t.pc = 0x223d0c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length+32) →
      t.readReg64 (.gpr 27#5) = aa →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.1 →
      t.readReg64 (.gpr 23#5) = ptr1 → KeepRegsV [20#5, 21#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 528#64) off0 cap1 ptr1 off1 (data ++ bs) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 152#64) ↦₆₄ aa) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 (data.length+32)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 528#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 152#64) ↦₆₄ aa) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (ensureSecret hmc s ptr off0 cap off data hv hf
    (((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 152#64) ↦₆₄ aa) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗ F) target post hpc hrun hal ptrR ?_)
  · simp only [sepConj_assoc]
  intro u cap1 ptr1 off1 hv1 room up ur ua us uptr ku
  refine Harness.Sha2.Sched.pre_eq ?_ (deliver u ptr1 off0 cap1 off1 data v r aa hv1 room bs eq
    (stackFrameAt s.sp 112 ∗ F) target post up ur ua uptr
    ((ku.1 22#5 (by decide)).trans x22) ((ku.1 25#5 (by decide)).trans x25) ((ku.1 19#5 (by decide)).trans x19) ((ku.1 24#5 (by decide)).trans x24) ((ku.1 27#5 (by decide)).trans x27) ((ku.1 26#5 (by decide)).trans x26) ((ku.1 28#5 (by decide)).trans x28) ((ku.1 29#5 (by decide)).trans x29) ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts t22 t27 t25 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 (vio_put _ _ _ _ _ hv1 room) tp tr ta
    (ts.trans us) t22 t27 t25 ((kt.1 23#5 (by decide)).trans uptr)
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us];frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem putNode (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (room : data.length+32 ≤ cap) (bs : List (BitVec 8)) (bl : bs.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223d60#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (xL : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (next : ∀ t : State, t.pc = 0x223d74#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 23#5) = ptr → KeepRegsV [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t → SepWP Harness.Text.textProg target t
      (VMo (s.sp + 528#64) off0 cap ptr off (data ++ bs) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 616#64) ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 528#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 616#64) ↦ₛ bs) ∗ F) post := by
  have hc : cap < 2^62 := by obtain ⟨_,_,_,_,_,_,_,_⟩ := hv;omega
  rw [vmo_room _ _ _ _ _ _ room hc]
  simp only [sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]
  have hcode := sign32_hasCode
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length) (s.sp + 616#64) bs (by omega)
    (((s.sp + 528#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 536#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length+32)) (cap-(data.length+32)) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) 0x223d74#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,HeapAt,bl];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,bl]
  intro t tp tr ta ts ct _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,cv⟩ := ct
  simp only [wp_norm] at ts c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 cv
  have cx : KeepRegsV [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t := by
    refine ⟨fun j hj => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · assumption
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts (c22.trans xL) c23 cx)
  rw [← vmo_put _ _ _ _ _ _ _ bl]
  simp only [wp_norm,HeapAt];try frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem appendNode (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+32) ≤ 0x1000000) (bs : List (BitVec 8)) (bl : bs.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223d50#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (xL : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data.length+32) off1 ptr1 → t.pc = 0x223d74#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
      t.readReg64 (.gpr 23#5) = ptr1 → KeepRegsV [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 528#64) off0 cap1 ptr1 off1 (data ++ bs) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 616#64) ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 528#64) off0 cap ptr off data ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 616#64) ↦ₛ bs) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (ensureNode hmc s ptr off0 cap off data hv hf
    (((s.sp + 616#64) ↦ₛ bs) ∗ F) target post hpc hrun hal xL ?_)
  · simp only [sepConj_assoc]
  intro u cap1 ptr1 off1 hv1 room up ur ua us ul ku
  refine Harness.Sha2.Sched.pre_eq ?_ (putNode hmc u ptr1 off0 cap1 off1 data hv1 room bs bl F target post up ur ua ul ?_)
  · rw [us]
  intro t tp tr ta ts tl tm kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 (vio_put _ _ _ _ _ hv1 room) tp tr ta
    (ts.trans us) tl tm ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us]

end Harness.Sha2.Sign32
