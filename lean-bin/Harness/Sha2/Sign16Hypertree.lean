import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16LoopEnter
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy16LayerTail
import Harness.Sha2.Vfy16LayerCall
import Harness.Shake.Sign16Layer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
theorem htExit (s : State) (out fp ptr : BitVec 64) (fl hl : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x214f6c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 hl)
    (x29 : s.readReg64 (.gpr 29#5) = ptr)
    (next : ∀ t : State, t.pc = 0x214f74#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fl →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 hl →
      t.readReg64 (.gpr 29#5) = ptr →
      t.readReg64 (.gpr 24#5) = fp →
      t.readReg64 (.gpr 22#5) = out → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₆₄ out) ∗
       ((s.sp + 72#64) ↦₆₄ fp) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 fl) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ out) ∗
       ((s.sp + 72#64) ↦₆₄ fp) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 fl) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals simp [wp_norm] <;> assumption

set_option maxRecDepth 26000 in
set_option maxHeartbeats 32000000 in
theorem completeTree (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (P out fp : BitVec 64) (fl T i hp d : Nat) (pk sk msg : List (BitVec 8)) (hpk : pk.length = 16) (hsk : sk.length = 16) (hmsg : msg.length = 16)
    (hT : T < 2^64) (hi : i < 2^hp) (hp0 : 0 < hp) (hh : hp ≤ 9) (hd0 : 0 < d) (hd : d ≤ 22)
    (lo : Nat) (hf : lo + 2684000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214540#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 T)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fl)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 i)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x24 : s.readReg64 (.gpr 24#5) = fp)
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (next : ∀ (t : State) (ptr : BitVec 64) (off : Nat) (J1 : SepProp),
      lo ≤ off → off ≤ lo+2684000 → (htBytes pk sk msg T i hp d).length = d*(560+16*hp) →
      t.pc = 0x214f74#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fl →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((htBytes pk sk msg T i hp d).length) →
      t.readReg64 (.gpr 29#5) = ptr →
      t.readReg64 (.gpr 24#5) = fp →
      t.readReg64 (.gpr 22#5) = out →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 4848#64) 24 ∗
       (ptr ↦ₛ (htBytes pk sk msg T i hp d)) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗
       J1 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       ((s.sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗
       memRegion (s.sp + 512#64) 8 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (s.sp + 536#64) 24 ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 9144#64) 4 ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       RoX ∗
       Work s.sp ∗
       HeapAt lo ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (htStart s P out fp fl T i hp d hT hi hp0 hh hd0 hd
    (memRegion s.sp 4 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (s.sp + 536#64) 24 ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗ ThashVals16.Tab2 ∗ Zeros ∗ Fifteens ∗ Ones ∗ TreeTyp ∗ PairLen ∗
       Work s.sp ∗
       HeapAt lo ∗ F) target post hpc hrun hal x21 x20 x23 x19 x22 x24 x25 ?_)
  · rw [RoX,RoW];frame_perm
  intro u up ur ua us ureg cu
  have budget : lo+122000*d ≤ 0x1000000 := by
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 122000 hd) lo) hf
  refine Harness.Sha2.Sched.pre_eq ?_ (runLayers hms hmc pk sk hpk hsk d hp hp0 hh hd d u
    ([],msg,T,i) 0 0 1#64 lo (((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((s.sp + 40#64) ↦₆₄ out) ∗
       ((s.sp + 72#64) ↦₆₄ fp) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 fl) ∗ F) target post (Nat.zero_add _) hd0
    ⟨by simp,hmsg,hT,hi⟩ (vj_empty (s.sp + 496#64) (560+16*hp)).1 budget up ur ua ?_ ?_)
  · rw [us,HTMem,Bank,RoX,RoW]
    simp only [List.length_nil,(vj_empty (s.sp + 496#64) (560+16*hp)).2,BitVec.add_assoc,BitVec.reduceAdd]
    frame_perm
  · exact ureg
  intro v y cap ptr off J ey by1 hv low high vp vr va vs vreg cv
  have length := by1.1
  have ysig : (htBytes pk sk msg T i hp d) = y.1 := by rw [ey];rfl
  rw [ysig] at next
  obtain ⟨v28, v29, v21, v26, v27, v19, v24⟩ := vreg
  refine Harness.Sha2.Sched.pre_eq ?_ (htExit v out fp ptr fl y.1.length
    (memRegion s.sp 4 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 520#64) ↦ₛ y.2.1) ∗
       memRegion (s.sp + 536#64) 24 ∗
       memRegion (s.sp + 560#64) 4288 ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       RoX ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 504#64) ↦₆₄ ptr) ∗
       ((s.sp + 512#64) ↦₆₄ BitVec.ofNat 64 y.1.length) ∗
       memRegion (ptr + BitVec.ofNat 64 y.1.length) (cap - y.1.length) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       J ∗
       memRegion (s.sp + 4872#64) 4264 ∗
       memRegion (s.sp + 4848#64) 24 ∗
       (ptr ↦ₛ y.1) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗ F)
    target post vp vr va v28 v29 ?_)
  · rw [vs,us,HTMem,Bank,splitWork s.sp 112 (by decide),VJ,memRegion_split' (b := (s.sp + 4848#64)) (N := 4288) (n := 24) (k := 4264)
      (b' := (s.sp + 4872#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro t tp tr ta ts t23 t28 t29 t24 t22 ct
  have hhd : off ≤ lo+2684000 :=
    Nat.le_trans high (Nat.add_le_add_left (Nat.mul_le_mul_left 122000 hd) lo)
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ptr off
    (((s.sp + 40#64) ↦₆₄ out) ∗
       ((s.sp + 72#64) ↦₆₄ fp) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 fl) ∗ memRegion s.sp 4 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 520#64) ↦ₛ y.2.1) ∗
       memRegion (s.sp + 536#64) 24 ∗
       memRegion (s.sp + 560#64) 4288 ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       RoX ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
       ((s.sp + 9144#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 504#64) ↦₆₄ ptr) ∗
       ((s.sp + 512#64) ↦₆₄ BitVec.ofNat 64 y.1.length) ∗
       memRegion (ptr + BitVec.ofNat 64 y.1.length) (cap - y.1.length) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       J ∗
       memRegion (s.sp + 4872#64) 4264) low hhd length tp tr ta (ts.trans (vs.trans us)) t23 t28 t29 t24 t22
    (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.Sign16
