import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Writes
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignRegs
import Harness.Shake.Sign32Epi
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem appendRandom (hmc : MemcpyOk) (s : State)
    (part : List (BitVec 8)) (hpart : part.length = 32) (off : Nat) (hf : off+32 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x223790#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ (t : State) (R : SepProp), t.pc = 0x2237d0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = 0#64 → KeepRegsV [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦₆₄ 32#64) ∗
       ((s.sp + 624#64) ↦₆₄ newPtr1 off) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗
       (newPtr1 off ↦ₛ part) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt (off+32) ∗
       R ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 616#64) 24 ∗
       ((s.sp + 288#64) ↦ₛ part) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  refine beginResult s (((s.sp + 288#64) ↦ₛ part) ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F) target post hpc hrun hal ?_
  intro u up ur ua us ul u0 u1 u2 u3 u4 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (growResult hmc u 1#64 [] 0 32 off rfl hf 0x2237b8#64
    (((s.sp + 288#64) ↦ₛ part) ∗ F) target post up ur ua ul (by rw [us];exact u0) u1 u2 u3 u4 ?_)
  · rw [us,pointsToBytes_nil,emp_sepConj];frame_perm
  intro v J vp vr va vs kv
  refine Harness.Sha2.Sched.pre_eq ?_ (writeRandom hmc v 32 (newPtr1 off) part hpart
    (HeapAt (off+32) ∗ stackFrameAt s.sp 112 ∗ J ∗ F) target post vp vr va ?_)
  · rw [vs,us,show rnc1 0 32 0 = 32 from rfl]
    simp only [pointsToBytes_nil,BitVec.ofNat_eq_ofNat,BitVec.add_zero,Nat.reduceAdd,Nat.reduceSub,
      Nat.sub_self,memRegion_zero,emp_sepConj]
    try frame_perm
  intro t tp tr ta ts tl kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t (((s.sp + 288#64) ↦ₛ part) ∗ J) tp tr ta (ts.trans (vs.trans us))
    tl (((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kv)).trans (KeepRegsV.mono (by decide) kt)))
  rw [vs,us];frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 19000000 in
theorem appendFors (hmc : MemcpyOk) (s : State) (dst src : BitVec 64) (pre part : List (BitVec 8))
    (old inc len g off : Nat) (hl : pre.length = len) (step : old+inc=len) (pg : part.length = g)
    (hg : 0 < g) (gh : g < 2^32) (hi : inc = 32)
    (hf : off+(rnc1 len g len) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2237d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 old)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 g)
    (next : ∀ (t : State) (R : SepProp), t.pc = 0x2237fc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ((rnc1 len g len)) → KeepRegsV [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 ((rnc1 len g len))) ∗
       ((s.sp + 624#64) ↦₆₄ newPtr1 off) ∗
       ((s.sp + 632#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (newPtr1 off ↦ₛ (pre ++ part)) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt (off+(rnc1 len g len)) ∗
       R ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 624#64) ↦₆₄ dst) ∗
       ((s.sp + 632#64) ↦₆₄ BitVec.ofNat 64 old) ∗
       (dst ↦ₛ pre) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗
       (src ↦ₛ part) ∗
       ((s.sp + 200#64) ↦₆₄ src) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (requestFors s old inc len g step hg gh hi
    (((s.sp + 624#64) ↦₆₄ dst) ∗
       (dst ↦ₛ pre) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗
       (src ↦ₛ part) ∗
       ((s.sp + 200#64) ↦₆₄ src) ∗ F) target post hpc hrun hal x19 x22 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (growResult hmc u dst pre len g off hl hf 0x223e30#64
    ((src ↦ₛ part) ∗
       ((s.sp + 200#64) ↦₆₄ src) ∗ F) target post up ur ua ul (by rw [us];exact u0) u1 u2 u3 u4 ?_)
  · rw [us];frame_perm
  intro v J vp vr va vs kv
  refine Harness.Sha2.Sched.pre_eq ?_ (writeFors hmc v len g src (rnc1 len g len) (newPtr1 off) part pg gh
    ((newPtr1 off ↦ₛ pre) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (len+g)) ((rnc1 len g len)-(len+g)) ∗
       HeapAt (off+(rnc1 len g len)) ∗
       stackFrameAt s.sp 112 ∗
       J ∗ F) target post vp vr va (((kv.1 22#5 (by decide)).trans (ku.1 22#5 (by decide))).trans x22) ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts t19 t21 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ((src ↦ₛ part) ∗
       ((s.sp + 200#64) ↦₆₄ src) ∗ memRegion (newPtr1 off + BitVec.ofNat 64 (len+g)) ((rnc1 len g len)-(len+g)) ∗ J) tp tr ta (ts.trans (vs.trans us))
    t19 t21 (((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kv)).trans (KeepRegsV.mono (by decide) kt)))
  rw [vs,us,pointsToBytes_append,hl]
  frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 19000000 in
theorem appendHt (hmc : MemcpyOk) (s : State) (dst src : BitVec 64) (pre part : List (BitVec 8))
    (old inc len g off : Nat) (hl : pre.length = len) (step : old+inc=len) (pg : part.length = g)
    (hg : 0 < g) (gh : g < 2^32)
    (hf : off+(rnc1 len g len) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2237fc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 old)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 inc)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 g)
    (x25 : s.readReg64 (.gpr 25#5) = src)
    (next : ∀ (t : State) (R : SepProp), t.pc = 0x223824#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len → KeepRegsV [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 ((rnc1 len g len))) ∗
       ((s.sp + 624#64) ↦₆₄ newPtr1 off) ∗
       ((s.sp + 632#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       (newPtr1 off ↦ₛ (pre ++ part)) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt (off+(rnc1 len g len)) ∗
       R ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 624#64) ↦₆₄ dst) ∗
       ((s.sp + 632#64) ↦₆₄ BitVec.ofNat 64 old) ∗
       (dst ↦ₛ pre) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗
       (src ↦ₛ part) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (requestHt s old inc len g step hg gh
    (((s.sp + 624#64) ↦₆₄ dst) ∗
       (dst ↦ₛ pre) ∗
       stackFrameAt s.sp 112 ∗
       HeapAt off ∗
       (src ↦ₛ part) ∗ F) target post hpc hrun hal x19 x21 x22 x24 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (growResult hmc u dst pre len g off hl hf 0x223e58#64
    ((src ↦ₛ part) ∗ F) target post up ur ua ul (by rw [us];exact u0) u1 u2 u3 u4 ?_)
  · rw [us];frame_perm
  intro v J vp vr va vs kv
  refine Harness.Sha2.Sched.pre_eq ?_ (writeHt hmc v len g src (rnc1 len g len) (newPtr1 off) part pg gh
    ((newPtr1 off ↦ₛ pre) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (len+g)) ((rnc1 len g len)-(len+g)) ∗
       HeapAt (off+(rnc1 len g len)) ∗
       stackFrameAt s.sp 112 ∗
       J ∗ F) target post vp vr va (((kv.1 24#5 (by decide)).trans (ku.1 24#5 (by decide))).trans x24) (((kv.1 25#5 (by decide)).trans (ku.1 25#5 (by decide))).trans x25) ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts t19 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ((src ↦ₛ part) ∗ memRegion (newPtr1 off + BitVec.ofNat 64 (len+g)) ((rnc1 len g len)-(len+g)) ∗ J) tp tr ta (ts.trans (vs.trans us))
    t19 (((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kv)).trans (KeepRegsV.mono (by decide) kt)))
  rw [vs,us,pointsToBytes_append,hl]
  frame_perm

end Harness.Sha2.Sign32
