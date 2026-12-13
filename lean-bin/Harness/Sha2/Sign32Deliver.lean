import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Deposit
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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem deliver (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (v r : Spec.SHA256.State) (aa : BitVec 64)
    (hv : VIo off0 cap data.length off ptr) (room : data.length+32 ≤ cap)
    (bs : List (BitVec 8)) (eq : bs = [((r.1 + v.1)).extractLsb' 24 8, ((r.1 + v.1)).extractLsb' 16 8, ((r.1 + v.1)).extractLsb' 8 8, ((r.1 + v.1)).extractLsb' 0 8,
      ((r.2.1 + v.2.1)).extractLsb' 24 8, ((r.2.1 + v.2.1)).extractLsb' 16 8, ((r.2.1 + v.2.1)).extractLsb' 8 8, ((r.2.1 + v.2.1)).extractLsb' 0 8,
      ((r.2.2.1 + v.2.2.1)).extractLsb' 24 8, ((r.2.2.1 + v.2.2.1)).extractLsb' 16 8, ((r.2.2.1 + v.2.2.1)).extractLsb' 8 8, ((r.2.2.1 + v.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.1 + v.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.1 + v.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.1 + v.2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.2.1 + v.2.2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 24 8, ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 16 8, ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 8 8, ((r.2.2.2.2.2.2.2 + v.2.2.2.2.2.2.2)).extractLsb' 0 8])
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223b9c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (ptrR : s.readReg64 (.gpr 23#5) = ptr)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 r.1)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.1)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 r.2.2.1)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 r.2.2.2.1)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 r.2.2.2.2.1)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 r.2.2.2.2.2.1)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.1)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.2)
    (next : ∀ t : State, t.pc = 0x223d0c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length+32) →
      t.readReg64 (.gpr 27#5) = aa →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.1 → KeepRegsV [17#5, 20#5, 21#5, 23#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 528#64) off0 cap ptr off (data ++ bs) ∗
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
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post := by
  have hc : cap < 2^62 := by obtain ⟨_,_,_,_,_,_,_,_⟩ := hv; omega
  have bl : bs.length = 32 := by rw [eq];rfl
  rw [vmo_room _ _ _ _ _ _ room hc]
  rw [memRegion_split' (b := (ptr + BitVec.ofNat 64 data.length)) (N := 32) (n := 1) (k := 31)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 1#64)) rfl rfl (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 1#64)) (N := 31) (n := 1) (k := 30)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 2#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 2#64)) (N := 30) (n := 1) (k := 29)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 3#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 3#64)) (N := 29) (n := 1) (k := 28)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 4#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 4#64)) (N := 28) (n := 1) (k := 27)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 5#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 5#64)) (N := 27) (n := 1) (k := 26)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 6#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 6#64)) (N := 26) (n := 1) (k := 25)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 7#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 7#64)) (N := 25) (n := 1) (k := 24)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 8#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 8#64)) (N := 24) (n := 1) (k := 23)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 9#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 9#64)) (N := 23) (n := 1) (k := 22)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 10#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 10#64)) (N := 22) (n := 1) (k := 21)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 11#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 11#64)) (N := 21) (n := 1) (k := 20)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 12#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 12#64)) (N := 20) (n := 1) (k := 19)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 13#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 13#64)) (N := 19) (n := 1) (k := 18)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 14#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 14#64)) (N := 18) (n := 1) (k := 17)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 15#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 15#64)) (N := 17) (n := 1) (k := 16)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 16#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 16#64)) (N := 16) (n := 1) (k := 15)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 17#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 17#64)) (N := 15) (n := 1) (k := 14)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 18#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 18#64)) (N := 14) (n := 1) (k := 13)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 19#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 19#64)) (N := 13) (n := 1) (k := 12)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 20#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 20#64)) (N := 12) (n := 1) (k := 11)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 21#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 21#64)) (N := 11) (n := 1) (k := 10)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 22#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 22#64)) (N := 10) (n := 1) (k := 9)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 23#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 23#64)) (N := 9) (n := 1) (k := 8)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 24#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 24#64)) (N := 8) (n := 1) (k := 7)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 25#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 25#64)) (N := 7) (n := 1) (k := 6)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 26#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 26#64)) (N := 6) (n := 1) (k := 5)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 27#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 27#64)) (N := 5) (n := 1) (k := 4)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 28#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 28#64)) (N := 4) (n := 1) (k := 3)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 29#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 29#64)) (N := 3) (n := 1) (k := 2)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 30#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide),
    memRegion_split' (b := ((ptr + BitVec.ofNat 64 data.length) + 30#64)) (N := 2) (n := 1) (k := 1)
      (b' := ((ptr + BitVec.ofNat 64 data.length) + 31#64)) rfl (by simp only [BitVec.add_assoc,BitVec.reduceAdd]) (by decide)]
  simp only [memRegion_one,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z31 => ?_
  refine SepWP.exists_elim fun z30 => ?_
  refine SepWP.exists_elim fun z29 => ?_
  refine SepWP.exists_elim fun z28 => ?_
  refine SepWP.exists_elim fun z27 => ?_
  refine SepWP.exists_elim fun z26 => ?_
  refine SepWP.exists_elim fun z25 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z23 => ?_
  refine SepWP.exists_elim fun z22 => ?_
  refine SepWP.exists_elim fun z21 => ?_
  refine SepWP.exists_elim fun z20 => ?_
  refine SepWP.exists_elim fun z19 => ?_
  refine SepWP.exists_elim fun z18 => ?_
  refine SepWP.exists_elim fun z17 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z15 => ?_
  refine SepWP.exists_elim fun z14 => ?_
  refine SepWP.exists_elim fun z13 => ?_
  refine SepWP.exists_elim fun z12 => ?_
  refine SepWP.exists_elim fun z11 => ?_
  refine SepWP.exists_elim fun z10 => ?_
  refine SepWP.exists_elim fun z9 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z7 => ?_
  refine SepWP.exists_elim fun z6 => ?_
  refine SepWP.exists_elim fun z5 => ?_
  refine SepWP.exists_elim fun z4 => ?_
  refine SepWP.exists_elim fun z3 => ?_
  refine SepWP.exists_elim fun z2 => ?_
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (feed s ptr data.length v r z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 aa
    (((s.sp + 528#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 536#64) ↦₆₄ ptr) ∗
       (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length+32)) (cap-(data.length+32)) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       HeapAt off ∗ F) target post hpc hrun hal ptrR x22 x25 x19 x24 x27 x26 x28 x29 ?_)
  · simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 tp tr ta ts y22 y27 y25 ct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts y22 y27 y25 ct)
  rw [← vmo_put _ _ _ _ _ _ _ bl,eq]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]
  frame_perm

end Harness.Sha2.Sign32
