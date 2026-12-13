import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Plant
import Harness.Sha2.Sign32Base
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

def signedForest (d : Info) (bytes : List (BitVec 8)) (a k : Nat) : List (BitVec 8) :=
  forest d (Spec.base2b bytes a k) a k

theorem lenSigned (d : Info) (bytes : List (BitVec 8)) (a k : Nat) :
    (signedForest d bytes a k).length = 32*(a+1)*k :=
  forest_len ..

theorem length205 (a k : Nat) (hA : a ≤ 14) (hk : k ≤ 35) :
    32*(a+1)*k ≤ 16800 := by
  have h := Nat.mul_le_mul (show 32*(a+1) ≤ 480 by omega) hk
  exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem consume (s : State) (d : Info) (dp md ptr : BitVec 64) (bytes : List (BitVec 8))
    (a k lo off0 cap off : Nat) (leaf mask : BitVec 64) (F : SepProp) :
    VMo (s.sp + 528#64) off0 cap ptr off (forest d (Spec.base2b bytes a k) a k) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((forest d (Spec.base2b bytes a k) a k).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 616#64) 256 ∗
       Cached s.sp d dp a k (BitVec.ofNat 64 bytes.length) md ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       ((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       (md ↦ₛ bytes) ∗ F ⊢
    VMo (s.sp + 528#64) off0 cap ptr off (signedForest d bytes a k) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       ((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 616#64) 256 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       (md ↦ₛ bytes) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       Env d ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       Work s.sp ∗ F := by
  unfold Cached signedForest
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 56#64) (BitVec.ofNat 64 bytes.length)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 64#64) (BitVec.ofNat 64 k)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 76#64) (((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 80#64) ((0x3b0#32 ++ 0x0#32))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 88#64) ((iv d).2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 92#64) (((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 96#64) ((((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 104#64) ((((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 124#64) (((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 128#64) (((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 132#64) ((0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 136#64) (((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 140#64) ((0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 144#64) (md)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 152#64) (BitVec.ofNat 64 a)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 160#64) (dp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 168#64) (BitVec.ofNat 32 a)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 184#64) ((iv d).2.2.2.2.2.2.2)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 188#64) ((iv d).2.2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 192#64) ((iv d).2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 196#64) ((iv d).2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 200#64) ((iv d).2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 216#64) ((iv d).2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 4936#64) ((iv d).1)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem signForest (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (d : Info) (md : BitVec 64) (bytes : List (BitVec 8)) (a k lo : Nat)
    (g : Valid d 32) (loc : Local d s.sp) (ha : 0 < a) (hA : a ≤ 14) (hk0 : 0 < k) (hk : k ≤ 35)
    (hbl : bytes.length < 2^32) (hL : (a*k+7)/8 ≤ bytes.length) (hf : lo+70000 ≤ 0x1000000) (leaf mask : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2236e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = leaf)
    (x23 : s.readReg64 (.gpr 23#5) = mask)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 bytes.length)
    (x29 : s.readReg64 (.gpr 29#5) = md)
    (next : ∀ (t : State) (off0 cap : Nat) (ptr : BitVec 64) (off : Nat),
      lo ≤ off0 → off0 ≤ lo+900 → VIo off0 cap (signedForest d bytes a k).length off ptr → t.pc = 0x223e04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((signedForest d bytes a k).length) →
      t.readReg64 (.gpr 23#5) = ptr →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 bytes.length →
      t.readReg64 (.gpr 29#5) = md → (∀ r ∈ [20#5, 21#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 528#64) off0 cap ptr off (signedForest d bytes a k) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       ((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 616#64) 256 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       (md ↦ₛ bytes) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       Env d ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       Work s.sp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 528#64) 8 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 640#64) 232 ∗
       Env d ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       Work s.sp ∗
       ((s.sp + 616#64) ↦₆₄ 0#64) ∗
       ((s.sp + 624#64) ↦₆₄ 4#64) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗
       HeapAt lo ∗
       (md ↦ₛ bytes) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (base2b (go_ok hmc) md bytes a k lo (by omega) ha hbl hk0 (by omega)
    (by omega) hL s leaf mask
    (stackFrameAt (s.sp-112#64) 20368 ∗ memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 528#64) 8 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 640#64) 232 ∗
       Env d ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗ F) target post hpc hrun hal x19 x23 x26 x27 x28 x29 ?_)
  · rw [splitWork s.sp 112 (by decide),show (20480:Nat)-112=20368 from rfl];frame_perm
  intro u dp c gap off0 v up ur ua us u8 ku
  have bound : lo ≤ off0 ∧ off0 ≤ lo+900 := by
    obtain ⟨_,h1,h2,h3,h4⟩ := v
    rcases h4 with ⟨_,_,e,_⟩ | ⟨_,_,e⟩ <;> omega
  have hd : (Spec.base2b bytes a k).length = k := Shake.Fpk16.b2bGo_length ..
  have limit := length205 a k hA hk
  refine Harness.Sha2.Sched.pre_eq ?_ (plant hms hmc u d dp a k (BitVec.ofNat 64 bytes.length)
    md (Spec.base2b bytes a k) lo c gap off0 hd (Shake.Fpk16.b2bGo_lt bytes a k 0 0 0) v g
    (by rw [us];exact loc) hA ha hk hk0 (by rw [forest_len];omega)
    (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗ (md ↦ₛ bytes) ∗ F) target post up ur ua
    ((ku.1 27#5 (by decide)).trans x27) ((ku.1 26#5 (by decide)).trans x26) ((ku.1 28#5 (by decide)).trans x28) ((ku.1 29#5 (by decide)).trans x29) ?_)
  · rw [us,splitWork s.sp 112 (by decide),show (20480:Nat)-112=20368 from rfl]
    simp only [VecMemS,show Shake.Sign16.B2.enc = Shake.Fpk16.enc from rfl,newPtr1]
    frame_perm
  intro t cap ptr off hv tp tr ta ts t22 t27 t26 t28 t29 t23 kt
  refine SepWP.weaken_pre ?_ (next t off0 cap ptr off bound.1 bound.2 hv tp tr ta (ts.trans us)
    t22 t23 t26 t27 t28 t29
    ⟨fun r h => (kt.1 r h).trans (ku.1 r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢;rcases h with rfl|rfl <;> simp)),
      kt.2.trans (congrArg Prod.snd ku.2.2)⟩)
  rw [us]
  exact consume s d dp md ptr bytes a k lo off0 cap off leaf mask F

end Harness.Sha2.Sign32
