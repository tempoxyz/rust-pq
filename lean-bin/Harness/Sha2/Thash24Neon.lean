import Harness.Sha2.Thash24Code
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Kg24Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Thash24Shift
import Harness.Sha2.Thash24Zip
import Harness.Sha2.Thash24Scatter
import Harness.Sha2.Thash24ScatterTail
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 48000 in
set_option maxHeartbeats 19000000 in
theorem serialize (s : State) (a ptr : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (len : Nat) (hpos : 22 < len) (hlen : len < 2^28) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221668#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = a)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 w3)
    (hx26 : s.readReg64 (.gpr 26#5) = tree)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 layer)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x221840#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = ptr →
      t.readReg64 (.gpr 24#5) = 22#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 8#64) ↦₆₄ 22#64) ∗
       ((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((s.sp + 24#64) ↦₆₄ 22#64) ∗
       (ptr ↦ₛ adc layer tree typ kp w2 w3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 8#64) ↦₆₄ 22#64) ∗
       ((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((s.sp + 24#64) ↦₆₄ 0#64) ∗
       memRegion ptr 22 ∗ F) post := by
  refine shift s a layer tree typ kp w2 w3 _ target post hpc hrun hal hx23 hx25 hx26 ?_
  intro t tp tr ta ts tv0 tv1 tv3 tv4 tv2 t8 t9 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (zip_lanes t ptr tree typ kp w2 w3
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ memRegion ptr 22 ∗ F) target post tp tr ta
    tv0 tv1 tv3 tv4 tv2 t8 t9 ?_)
  · rw [ts];frame_perm
  intro u upc ur ua us uv0 uv3 uv2 uv4 uv5 uv1 u8 u9 u10 u23 ku
  have us0 := us.trans ts
  rw [ts]
  rw [memRegion_split' (b := ptr) (N := 22) (n := 1) (k := 21)
      (b' := (ptr + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := (ptr + 1#64)) (N := 21) (n := 1) (k := 20)
      (b' := (ptr + 2#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 2#64)) (N := 20) (n := 1) (k := 19)
      (b' := (ptr + 3#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 3#64)) (N := 19) (n := 1) (k := 18)
      (b' := (ptr + 4#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 4#64)) (N := 18) (n := 1) (k := 17)
      (b' := (ptr + 5#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 5#64)) (N := 17) (n := 1) (k := 16)
      (b' := (ptr + 6#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 6#64)) (N := 16) (n := 1) (k := 15)
      (b' := (ptr + 7#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 7#64)) (N := 15) (n := 1) (k := 14)
      (b' := (ptr + 8#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 8#64)) (N := 14) (n := 1) (k := 13)
      (b' := (ptr + 9#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 9#64)) (N := 13) (n := 1) (k := 12)
      (b' := (ptr + 10#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 10#64)) (N := 12) (n := 1) (k := 11)
      (b' := (ptr + 11#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 11#64)) (N := 11) (n := 1) (k := 10)
      (b' := (ptr + 12#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 12#64)) (N := 10) (n := 1) (k := 9)
      (b' := (ptr + 13#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 13#64)) (N := 9) (n := 1) (k := 8)
      (b' := (ptr + 14#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 14#64)) (N := 8) (n := 1) (k := 7)
      (b' := (ptr + 15#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 15#64)) (N := 7) (n := 1) (k := 6)
      (b' := (ptr + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 16#64)) (N := 6) (n := 1) (k := 5)
      (b' := (ptr + 17#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 17#64)) (N := 5) (n := 1) (k := 4)
      (b' := (ptr + 18#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 18#64)) (N := 4) (n := 1) (k := 3)
      (b' := (ptr + 19#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 19#64)) (N := 3) (n := 1) (k := 2)
      (b' := (ptr + 20#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (ptr + 20#64)) (N := 2) (n := 1) (k := 1)
      (b' := (ptr + 21#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp (config := {maxSteps := 900000}) only [memRegion_one,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun o21 => ?_
  refine SepWP.exists_elim fun o20 => ?_
  refine SepWP.exists_elim fun o19 => ?_
  refine SepWP.exists_elim fun o18 => ?_
  refine SepWP.exists_elim fun o17 => ?_
  refine SepWP.exists_elim fun o16 => ?_
  refine SepWP.exists_elim fun o15 => ?_
  refine SepWP.exists_elim fun o14 => ?_
  refine SepWP.exists_elim fun o13 => ?_
  refine SepWP.exists_elim fun o12 => ?_
  refine SepWP.exists_elim fun o11 => ?_
  refine SepWP.exists_elim fun o10 => ?_
  refine SepWP.exists_elim fun o9 => ?_
  refine SepWP.exists_elim fun o8 => ?_
  refine SepWP.exists_elim fun o7 => ?_
  refine SepWP.exists_elim fun o6 => ?_
  refine SepWP.exists_elim fun o5 => ?_
  refine SepWP.exists_elim fun o4 => ?_
  refine SepWP.exists_elim fun o3 => ?_
  refine SepWP.exists_elim fun o2 => ?_
  refine SepWP.exists_elim fun o1 => ?_
  refine SepWP.exists_elim fun o0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (scatter u ptr layer tree typ kp w2 w3 o0 o1 o2 o3 o4 o5 o6 o8 o21
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 8#64) ↦₆₄ 22#64) ∗
       ((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((ptr + 7#64) ↦₈ o7) ∗
       ((ptr + 9#64) ↦₈ o9) ∗
       ((ptr + 10#64) ↦₈ o10) ∗
       ((ptr + 11#64) ↦₈ o11) ∗
       ((ptr + 12#64) ↦₈ o12) ∗
       ((ptr + 13#64) ↦₈ o13) ∗
       ((ptr + 14#64) ↦₈ o14) ∗
       ((ptr + 15#64) ↦₈ o15) ∗
       ((ptr + 16#64) ↦₈ o16) ∗
       ((ptr + 17#64) ↦₈ o17) ∗
       ((ptr + 18#64) ↦₈ o18) ∗
       ((ptr + 19#64) ↦₈ o19) ∗
       ((ptr + 20#64) ↦₈ o20) ∗ F) target post upc ur ua uv0 uv3 uv2 uv4 uv5 uv1 u8 u9 u10 u23
    ((ku.1 24#5 (by decide)).trans ((kt.1 24#5 (by decide)).trans hx24)) ?_)
  · rw [us0];frame_perm
  intro v b0 b1 b2 b3 b4 b5 b6 b8 b21 h0 h1 h2 h3 h4 h5 h6 h8 h21 vp vr va vs vec0 v10 v11 v12 v13 v14 v15 v24 kv
  subst b0 b1 b2 b3 b4 b5 b6 b8 b21
  have vs0 := vs.trans us0
  rw [us0]
  have hx := ((kv.1 21#5 (by decide)).trans ((ku.1 21#5 (by decide)).trans ((kt.1 21#5 (by decide)).trans hx21)))
  refine Harness.Sha2.Sched.pre_eq ?_ (scatter_tail v ptr layer tree typ kp w2 w3 len hpos hlen o7 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 8#64) ↦₆₄ 22#64) ∗
       ((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((s.sp + 24#64) ↦₆₄ 22#64) ∗
       (ptr ↦₈ layer.extractLsb' 0 8) ∗
       ((ptr + 1#64) ↦₈ tree.extractLsb' 56 8) ∗
       ((ptr + 2#64) ↦₈ tree.extractLsb' 48 8) ∗
       ((ptr + 3#64) ↦₈ tree.extractLsb' 40 8) ∗
       ((ptr + 4#64) ↦₈ tree.extractLsb' 32 8) ∗
       ((ptr + 5#64) ↦₈ tree.extractLsb' 24 8) ∗
       ((ptr + 6#64) ↦₈ tree.extractLsb' 16 8) ∗
       ((ptr + 8#64) ↦₈ tree.extractLsb' 0 8) ∗
       ((ptr + 21#64) ↦₈ w3.extractLsb' 0 8) ∗ F)
    target post vp vr va vec0 v10 v11 v12 v13 v14 v15 v24 hx ?_)
  · frame_perm
  intro z b7 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 zp zr za zs kz
  subst b7 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  refine Harness.Sha2.Sched.pre_eq ?_ (next z zp zr za (zs.trans vs0)
    ((kz.1 23#5 (by decide)).trans ((kv.1 23#5 (by decide)).trans u23)) ((kz.1 24#5 (by decide)).trans v24) ((((KeepRegs.mono (rs' := [19#5, 20#5, 21#5, 22#5, 27#5, 28#5]) (by decide) kt).trans (KeepRegs.mono (rs' := [19#5, 20#5, 21#5, 22#5, 27#5, 28#5]) (by decide) ku)).trans (KeepRegs.mono (rs' := [19#5, 20#5, 21#5, 22#5, 27#5, 28#5]) (by decide) kv)).trans (KeepRegs.mono (rs' := [19#5, 20#5, 21#5, 22#5, 27#5, 28#5]) (by decide) kz)))
  have ea : adc layer tree typ kp w2 w3 = _ := ThashVals16.adc_eq layer tree typ kp w2 w3
  rw [ea,ThashVals16.bytes22];ac_rfl

end Harness.Sha2.Thash24
