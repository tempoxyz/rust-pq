import Harness.Sha2.Fors24Code
import Harness.Sha2.FBatch24Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors24Pack
import Harness.Sha2.Fors24Shift
import Harness.Sha2.Fors24Narrow
import Harness.Sha2.Fors24Fields
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.FTreeReverse
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors24
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Sha2.FBatch24 Harness.Sha2.ThashVals16
arm64_proof_prelude

theorem asBytes (s : State) (d : Info) (h i : BitVec 32) :
    ((s.sp + 16#64) ↦ₛ adc 0#32 d.tree 3#32 d.kp h i) =
    ((s.sp + 16#64) ↦₈ 0#8) ∗
       ((s.sp + 17#64) ↦₈ (d.tree).extractLsb' 56 8) ∗
       ((s.sp + 18#64) ↦₈ (d.tree).extractLsb' 48 8) ∗
       ((s.sp + 19#64) ↦₈ (d.tree).extractLsb' 40 8) ∗
       ((s.sp + 20#64) ↦₈ (d.tree).extractLsb' 32 8) ∗
       ((s.sp + 21#64) ↦₈ (d.tree).extractLsb' 24 8) ∗
       ((s.sp + 22#64) ↦₈ (d.tree).extractLsb' 16 8) ∗
       ((s.sp + 23#64) ↦₈ (d.tree).extractLsb' 8 8) ∗
       ((s.sp + 24#64) ↦₈ (d.tree).extractLsb' 0 8) ∗
       ((s.sp + 25#64) ↦₈ 3#8) ∗
       ((s.sp + 26#64) ↦₈ (d.kp).extractLsb' 24 8) ∗
       ((s.sp + 27#64) ↦₈ (d.kp).extractLsb' 16 8) ∗
       ((s.sp + 28#64) ↦₈ (d.kp).extractLsb' 8 8) ∗
       ((s.sp + 29#64) ↦₈ (d.kp).extractLsb' 0 8) ∗
       ((s.sp + 30#64) ↦₈ (h).extractLsb' 24 8) ∗
       ((s.sp + 31#64) ↦₈ (h).extractLsb' 16 8) ∗
       ((s.sp + 32#64) ↦₈ (h).extractLsb' 8 8) ∗
       ((s.sp + 33#64) ↦₈ (h).extractLsb' 0 8) ∗
       ((s.sp + 34#64) ↦₈ (i).extractLsb' 24 8) ∗
       ((s.sp + 35#64) ↦₈ (i).extractLsb' 16 8) ∗
       ((s.sp + 36#64) ↦₈ (i).extractLsb' 8 8) ∗
       ((s.sp + 37#64) ↦₈ (i).extractLsb' 0 8) := by
  have e : adc 0#32 d.tree 3#32 d.kp h i = _ := ThashVals16.adc_eq 0#32 d.tree 3#32 d.kp h i
  rw [e]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd,
    BitVec.reduceExtractLsb']

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem prepare (s : State) (d : Info) (out : BitVec 64) (h i : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21dd94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = d.seed)
    (x20 : s.readReg64 (.gpr 20#5) = d.ap)
    (x21 : s.readReg64 (.gpr 21#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x23 : s.readReg64 (.gpr 23#5) = (s.sp + 16#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 h)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = d.tree)
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 16#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 30#5) = 0x21df14#64 →
      KeepRegs [27#5, 28#5] s t → SepWP Harness.Text.textProg target t
      (d.A ∗ Tables ∗ Tab2 ∗
       ((s.sp + 16#64) ↦ₛ adc 0#32 d.tree 3#32 d.kp h i) ∗
       ((s.sp + 86#64) ↦₈ 0x80#8) ∗
       ((s.sp + 142#64) ↦₁₆ 0x3006#16) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (d.A ∗ Tables ∗ Tab2 ∗
       memRegion (s.sp + 16#64) 22 ∗
       memRegion (s.sp + 86#64) 1 ∗
       memRegion (s.sp + 142#64) 2 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (lanesA s d out h i
    (memRegion (s.sp + 16#64) 1 ∗
       memRegion (s.sp + 33#64) 1 ∗
       memRegion (s.sp + 34#64) 1 ∗
       memRegion (s.sp + 37#64) 1 ∗
       memRegion (s.sp + 86#64) 1 ∗
       memRegion (s.sp + 17#64) 1 ∗
       memRegion (s.sp + 18#64) 1 ∗
       memRegion (s.sp + 19#64) 1 ∗
       memRegion (s.sp + 20#64) 1 ∗
       memRegion (s.sp + 21#64) 1 ∗
       memRegion (s.sp + 22#64) 1 ∗
       memRegion (s.sp + 23#64) 1 ∗
       memRegion (s.sp + 24#64) 1 ∗
       memRegion (s.sp + 35#64) 1 ∗
       memRegion (s.sp + 36#64) 1 ∗
       memRegion (s.sp + 25#64) 1 ∗
       memRegion (s.sp + 26#64) 1 ∗
       memRegion (s.sp + 27#64) 1 ∗
       memRegion (s.sp + 28#64) 1 ∗
       memRegion (s.sp + 29#64) 1 ∗
       memRegion (s.sp + 30#64) 1 ∗
       memRegion (s.sp + 31#64) 1 ∗
       memRegion (s.sp + 32#64) 1 ∗
       memRegion (s.sp + 142#64) 2 ∗ F) target post hpc hrun hal x19 x20 x21 x22 x23 x24 x25 x26 ?_)
  · rw [memRegion_split' (b := (s.sp + 16#64)) (N := 22) (n := 1) (k := 21)
      (b' := (s.sp + 17#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 17#64)) (N := 21) (n := 1) (k := 20)
      (b' := (s.sp + 18#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 18#64)) (N := 20) (n := 1) (k := 19)
      (b' := (s.sp + 19#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 19#64)) (N := 19) (n := 1) (k := 18)
      (b' := (s.sp + 20#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 20#64)) (N := 18) (n := 1) (k := 17)
      (b' := (s.sp + 21#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 21#64)) (N := 17) (n := 1) (k := 16)
      (b' := (s.sp + 22#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 22#64)) (N := 16) (n := 1) (k := 15)
      (b' := (s.sp + 23#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 23#64)) (N := 15) (n := 1) (k := 14)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 14) (n := 1) (k := 13)
      (b' := (s.sp + 25#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 25#64)) (N := 13) (n := 1) (k := 12)
      (b' := (s.sp + 26#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 26#64)) (N := 12) (n := 1) (k := 11)
      (b' := (s.sp + 27#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 27#64)) (N := 11) (n := 1) (k := 10)
      (b' := (s.sp + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 28#64)) (N := 10) (n := 1) (k := 9)
      (b' := (s.sp + 29#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 29#64)) (N := 9) (n := 1) (k := 8)
      (b' := (s.sp + 30#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 30#64)) (N := 8) (n := 1) (k := 7)
      (b' := (s.sp + 31#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 31#64)) (N := 7) (n := 1) (k := 6)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 6) (n := 1) (k := 5)
      (b' := (s.sp + 33#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 33#64)) (N := 5) (n := 1) (k := 4)
      (b' := (s.sp + 34#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 34#64)) (N := 4) (n := 1) (k := 3)
      (b' := (s.sp + 35#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 35#64)) (N := 3) (n := 1) (k := 2)
      (b' := (s.sp + 36#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 36#64)) (N := 2) (n := 1) (k := 1)
      (b' := (s.sp + 37#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro u up ur ua us u0 u1 u2 u8 u9 u10 u19 u21 u22 u23 u24 uv0 uv1 uv2 uv3 uv4 uv5 uv6 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (lanesB u d out h i (d.A ∗
       memRegion (s.sp + 17#64) 1 ∗
       memRegion (s.sp + 18#64) 1 ∗
       memRegion (s.sp + 19#64) 1 ∗
       memRegion (s.sp + 20#64) 1 ∗
       memRegion (s.sp + 21#64) 1 ∗
       memRegion (s.sp + 22#64) 1 ∗
       memRegion (s.sp + 23#64) 1 ∗
       memRegion (s.sp + 24#64) 1 ∗
       memRegion (s.sp + 35#64) 1 ∗
       memRegion (s.sp + 36#64) 1 ∗
       memRegion (s.sp + 25#64) 1 ∗
       memRegion (s.sp + 26#64) 1 ∗
       memRegion (s.sp + 27#64) 1 ∗
       memRegion (s.sp + 28#64) 1 ∗
       memRegion (s.sp + 29#64) 1 ∗
       memRegion (s.sp + 30#64) 1 ∗
       memRegion (s.sp + 31#64) 1 ∗
       memRegion (s.sp + 32#64) 1 ∗
       memRegion (s.sp + 142#64) 2 ∗ F) target post up ur ua
    (by rw [us];exact u0) u1 (by rw [us];exact u2) u8 u9 (by rw [us];exact u10) u19 u21 u22 (by rw [us];exact u23) u24 uv0 uv1 uv2 uv3 uv4 uv5 uv6 ?_)
  · rw [us];frame_perm
  intro v b16 b33 b34 b37 b86 vp vr va vs v0 v1 v2 v3 v4 v22 v10 v23 vv0 vv1 vv2 vv3 vv4 vv5 kv h16 h33 h34 h37 h86
  subst h16 h33 h34 h37 h86
  refine shift v d out h i _ target post vp vr va (by rw [vs];exact v0) v1 (by rw [vs];exact v2) v3 v4 v22 (by rw [vs];exact v10) (by rw [vs];exact v23) vv0 vv1 vv2 vv3 vv4 vv5 ?_
  intro w wp wr wa ws w0 w1 w2 w3 w4 w22 w10 w23 w8 wv0 wv1 wv3 wv4 kw
  refine Harness.Sha2.Sched.pre_eq ?_ (narrow w d out h i (d.A ∗
       ((s.sp + 16#64) ↦₈ 0#8) ∗
       ((s.sp + 33#64) ↦₈ (h).extractLsb' 0 8) ∗
       ((s.sp + 34#64) ↦₈ (i).extractLsb' 24 8) ∗
       ((s.sp + 37#64) ↦₈ (i).extractLsb' 0 8) ∗
       ((s.sp + 86#64) ↦₈ 0x80#8) ∗
       memRegion (s.sp + 25#64) 1 ∗
       memRegion (s.sp + 26#64) 1 ∗
       memRegion (s.sp + 27#64) 1 ∗
       memRegion (s.sp + 28#64) 1 ∗
       memRegion (s.sp + 29#64) 1 ∗
       memRegion (s.sp + 30#64) 1 ∗
       memRegion (s.sp + 31#64) 1 ∗
       memRegion (s.sp + 32#64) 1 ∗
       memRegion (s.sp + 142#64) 2 ∗ F) target post wp wr wa
    (by rw [ws];exact w0) w1 (by rw [ws];exact w2) w3 w4 w22 (by rw [ws];exact w10) (by rw [ws];exact w23) w8 wv0 wv1 wv3 wv4 ?_)
  · rw [ws,vs,us];frame_perm
  intro m b17 b18 b19 b20 b21 b22 b23 b24 b35 b36 mp mr ma ms m0 m1 m2 m3 m4 m22 m10 mv0 km h17 h18 h19 h20 h21 h22 h23 h24 h35 h36
  subst h17 h18 h19 h20 h21 h22 h23 h24 h35 h36
  refine Harness.Sha2.Sched.pre_eq ?_ (fields m d out h (((s.sp + 16#64) ↦₈ 0#8) ∗
       ((s.sp + 33#64) ↦₈ (h).extractLsb' 0 8) ∗
       ((s.sp + 34#64) ↦₈ (i).extractLsb' 24 8) ∗
       ((s.sp + 37#64) ↦₈ (i).extractLsb' 0 8) ∗
       ((s.sp + 86#64) ↦₈ 0x80#8) ∗
       ((s.sp + 17#64) ↦₈ (d.tree).extractLsb' 56 8) ∗
       ((s.sp + 18#64) ↦₈ (d.tree).extractLsb' 48 8) ∗
       ((s.sp + 19#64) ↦₈ (d.tree).extractLsb' 40 8) ∗
       ((s.sp + 20#64) ↦₈ (d.tree).extractLsb' 32 8) ∗
       ((s.sp + 21#64) ↦₈ (d.tree).extractLsb' 24 8) ∗
       ((s.sp + 22#64) ↦₈ (d.tree).extractLsb' 16 8) ∗
       ((s.sp + 23#64) ↦₈ (d.tree).extractLsb' 8 8) ∗
       ((s.sp + 24#64) ↦₈ (d.tree).extractLsb' 0 8) ∗
       ((s.sp + 35#64) ↦₈ (i).extractLsb' 16 8) ∗
       ((s.sp + 36#64) ↦₈ (i).extractLsb' 8 8) ∗
       d.A ∗ F) target post mp mr ma
    (by rw [ms];exact m0) m1 (by rw [ms];exact m2) m3 m4 m22 (by rw [ms];exact m10) mv0 ?_)
  · rw [ms,ws,vs,us];frame_perm
  intro t b25 b26 b27 b28 b29 b30 b31 b32 b142 tp tr ta ts t0 t1 t2 t3 t4 t22 t30 kt h25 h26 h27 h28 h29 h30 h31 h32 h142
  subst h25 h26 h27 h28 h29 h30 h31 h32 h142
  have msp := ms.trans (ws.trans (vs.trans us))
  rw [msp] at t0 t2
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans msp) t0 t1 t2 t3 t4 t22 t30
    (ku.trans (kv.trans (kw.trans (km.trans kt)))))
  rw [asBytes,msp]
  frame_perm

end Harness.Sha2.Fors24
